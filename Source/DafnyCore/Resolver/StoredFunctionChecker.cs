//-----------------------------------------------------------------------------
//
// Copyright by the contributors to the Dafny Project
// SPDX-License-Identifier: MIT
//
//-----------------------------------------------------------------------------
#nullable enable

using System.Collections.Generic;
using System.Linq;
using System.Threading;

namespace Microsoft.Dafny;

/// <summary>
/// This checker completes HigherOrderHeapAllocationChecker and HigherOrderHeapAllocationCheckerConstructor,
/// which prevent functions from being stored in the heap where they can reach themselves (aka Landin's knots):
///   * a function that reads the heap ( ~> ) can reach anything in the heap, so it must not be stored there;
///   * any function can reach the constant fields of its arguments, so it must not be stored in a constant field
///     if it can get from an argument to an object of the class that declares the field.
/// Those checkers look at one module at a time, and at the types in assignments as that module sees them. This one
/// runs on the whole, resolved program, when all types are visible. It also finds functions
///   * in the constructor parameters of datatypes, and in the datatypes that extend a trait;
///   * in values whose type is a type parameter, by looking at every instantiation of that type parameter;
///   * in what is stored without an assignment expression: array initializers, results of method calls, and the
///     parameters and yielded values of iterators.
/// </summary>
class StoredFunctionChecker : ASTVisitor<IASTVisitorContext> {
  private const string Prefix = "To prevent the creation of non-terminating functions, ";

  /// <summary>
  /// Where a value is stored: in a constant field of a "Host" object, or, if "Host" is null, in a mutable field or an
  /// array. If "IsArgument" holds, it is not the value that is stored, but a function that gets the value as an argument.
  /// </summary>
  private readonly record struct Place(TopLevelDecl? Host, bool IsArgument);

  private readonly ErrorReporter reporter;
  private readonly CancellationToken cancellationToken;
  private readonly Dictionary<ModuleDefinition, ModuleDefinition> replacements;
  private readonly List<TopLevelDecl> declarations;
  private readonly Dictionary<TraitDecl, List<TopLevelDeclWithMembers>> implementers = new();
  private readonly Dictionary<TopLevelDecl, int> declarationIds = new();

  private readonly List<(Place Place, Type Type, IOrigin Origin)> stores = [];
  // For each type parameter, the types that instantiate it, identified by their keys
  private readonly Dictionary<TypeParameter, Dictionary<string, (Type Type, IOrigin Origin)>> instantiations = new();
  // The places where values of a type parameter are stored
  private readonly HashSet<(TypeParameter, Place)> parameterPlaces = [];
  private readonly Queue<(TypeParameter, Place)> newParameterPlaces = new();

  private StoredFunctionChecker(Program program, CancellationToken cancellationToken) {
    reporter = program.Reporter;
    this.cancellationToken = cancellationToken;
    replacements = program.Replacements;
    declarations = program.RawModules().SelectMany(module => module.TopLevelDecls).ToList();
  }

  /// <summary>
  /// Requires that the program was resolved without errors, and that scopes are disabled.
  /// </summary>
  public static void Check(Program program, CancellationToken cancellationToken) {
    new StoredFunctionChecker(program, cancellationToken).Check();
  }

  private void Check() {
    foreach (var decl in declarations.OfType<TopLevelDeclWithMembers>()) {
      CollectParents(decl);
      CollectReplacement(decl);
    }
    foreach (var iterator in declarations.OfType<IteratorDecl>()) {
      // The generated constructor stores the parameters without an assignment
      foreach (var parameter in iterator.Ins) {
        stores.Add((new Place(iterator, false), parameter.Type, parameter.Origin));
      }
    }
    foreach (var decl in declarations) {
      cancellationToken.ThrowIfCancellationRequested();
      VisitOneDeclaration(decl);
    }

    var reported = new HashSet<object>();
    foreach (var (place, type, origin) in stores) {
      if (FindFunction(place, type) is { } problem && reported.Add(origin)) {
        reporter.Error(MessageSource.Resolver, origin, $"{Prefix}a value of type '{type}' cannot be stored here, because it {problem}");
      }
    }
    while (newParameterPlaces.TryDequeue(out var item)) {
      cancellationToken.ThrowIfCancellationRequested();
      var (parameter, place) = item;
      foreach (var (type, origin) in instantiations.GetValueOrDefault(parameter)?.Values.ToList() ?? []) {
        // If the type parameter is one of the host itself, then this instantiation also says which instances of the host are meant
        (int, Type)? hostArgument = place.Host?.TypeArgs.IndexOf(parameter) is >= 0 and var index ? (index, type) : null;
        if (FindFunction(place, type, hostArgument) is { } problem &&
            reported.Add((parameter, origin))) {
          reporter.Error(MessageSource.Resolver, origin,
            $"{Prefix}type parameter '{parameter.Name}' of '{ParentName(parameter)}' cannot be instantiated with '{type}': " +
            $"values of '{parameter.Name}' are {(place.IsArgument ? "arguments of functions that are " : "")}stored in the heap, and a value of type '{type}' {problem}");
        }
      }
    }
  }

  private static string? ParentName(TypeParameter parameter) {
    return parameter.Parent switch {
      MemberDecl member => member.FullDafnyName,
      TopLevelDecl decl => decl.FullDafnyName,
      var parent => parent?.FullName
    };
  }

  // ---------- Declarations ----------

  private void CollectParents(TopLevelDeclWithMembers decl) {
    foreach (var trait in decl.TraitAncestors()) {
      if (!implementers.TryGetValue(trait, out var list)) {
        implementers[trait] = list = [];
      }
      list.Add(decl);
      Instantiate(trait.TypeArgs, trait.TypeArgs.ConvertAll(tp => decl.ParentFormalTypeParametersToActuals[tp]), decl.Origin);
    }
    // A call of a trait member can run any member that overrides it
    foreach (var member in decl.Members) {
      if (member.OverriddenMember is { } overridden) {
        InstantiateWithParameters(TypeArgsOf(member), TypeArgsOf(overridden), member.Origin);
      }
    }
  }

  /// <summary>
  /// The declaration that replaces "decl", if it is declared in a replaceable module that is replaced.
  /// </summary>
  private TopLevelDecl Replacement(TopLevelDecl decl) {
    return replacements.GetValueOrDefault(decl.EnclosingModuleDefinition)?.TopLevelDecls.FirstOrDefault(d => d.Name == decl.Name) ?? decl;
  }

  private void CollectReplacement(TopLevelDeclWithMembers decl) {
    if (Replacement(decl) is not TopLevelDeclWithMembers replacement || replacement == decl) {
      return;
    }
    InstantiateWithParameters(replacement.TypeArgs, decl.TypeArgs, replacement.Origin);
    foreach (var member in decl.Members) {
      if (replacement.Members.Find(m => m.Name == member.Name) is { } replacingMember) {
        InstantiateWithParameters(TypeArgsOf(replacingMember), TypeArgsOf(member), replacingMember.Origin);
      }
    }
  }

  private static List<TypeParameter> TypeArgsOf(MemberDecl member) {
    return (member as ICallable)?.TypeArgs ?? [];
  }

  private void InstantiateWithParameters(List<TypeParameter> formals, List<TypeParameter> actuals, IOrigin origin) {
    Instantiate(formals, actuals.ConvertAll(tp => (Type)new UserDefinedType(tp)), origin);
  }

  private void Instantiate(List<TypeParameter> formals, List<Type> actuals, IOrigin origin) {
    foreach (var (formal, actual) in formals.Zip(actuals)) {
      if (!instantiations.TryGetValue(formal, out var types)) {
        instantiations[formal] = types = new();
      }
      types.TryAdd(Key(actual), (actual, origin));
    }
  }

  // ---------- Statements and expressions ----------

  public override IASTVisitorContext GetContext(IASTVisitorContext astVisitorContext, bool inFunctionPostcondition) {
    return astVisitorContext;
  }

  protected override bool VisitOneStatement(Statement stmt, IASTVisitorContext context) {
    switch (stmt) {
      case ProduceStmt { HiddenUpdate: { } update }:
        // The assignments that "return" and "yield" stand for are not among the substatements
        VisitStatement(update, context);
        return false;
      case SingleAssignStmt { Rhs: ExprRhs { Expr: { } value } } assign:
        AddStore(assign.Lhs, value.Type, stmt.Origin);
        break;
      case SingleAssignStmt { Rhs: AllocateClass allocation } when Expand(allocation.Type) is UserDefinedType { ResolvedClass: { } decl } type:
        Instantiate(decl.TypeArgs, type.TypeArgs, stmt.Origin);
        break;
      case SingleAssignStmt { Rhs: AllocateArray allocation }:
        if (allocation.ElementInit is { } init) {
          stores.Add((new Place(null, false), init.Type.AsArrowType.Result, init.Origin));
        }
        foreach (var element in allocation.InitDisplay ?? []) {
          stores.Add((new Place(null, false), element.Type, element.Origin));
        }
        break;
      case CallStmt call:
        var substitution = call.MethodSelect.TypeArgumentSubstitutionsWithParents();
        foreach (var (lhs, result) in call.Lhs.Zip(call.Method.Outs)) {
          AddStore(lhs, result.Type.Subst(substitution), lhs.Origin);
        }
        break;
    }
    return base.VisitOneStatement(stmt, context);
  }

  private void AddStore(Expression lhs, Type type, IOrigin origin) {
    switch (lhs.Resolved) {
      case MemberSelectExpr { Member: Field field, Obj: { } obj }:
        stores.Add((new Place(field.IsMutable ? null : (Expand(obj.Type) as UserDefinedType)?.ResolvedClass, false), type, origin));
        break;
      case SeqSelectExpr or MultiSelectExpr:
        stores.Add((new Place(null, false), type, origin));
        break;
    }
  }

  protected override bool VisitOneExpression(Expression expr, IASTVisitorContext context) {
    switch (expr) {
      case MemberSelectExpr { Member: Function or MethodOrConstructor } select:
        InstantiateMember(select.Member, select.TypeApplicationAtEnclosingClass, select.TypeApplicationJustMember);
        break;
      case FunctionCallExpr call:
        InstantiateMember(call.Function, call.TypeApplication_AtEnclosingClass, call.TypeApplication_JustFunction);
        break;
    }
    // Members get the type arguments of "this" from its allocation, or, if it is not an object, from the type of any expression
    if (expr.Type != null && Expand(expr.Type) is UserDefinedType { ResolvedClass: { } decl and not ClassLikeDecl } type) {
      Instantiate(decl.TypeArgs, type.TypeArgs, expr.Origin);
    }
    return base.VisitOneExpression(expr, context);

    void InstantiateMember(MemberDecl member, List<Type> classTypeArgs, List<Type> memberTypeArgs) {
      if (member.IsStatic) {
        Instantiate(member.EnclosingClass!.TypeArgs, classTypeArgs, expr.Origin);
      }
      Instantiate(TypeArgsOf(member), memberTypeArgs, expr.Origin);
    }
  }

  // ---------- Types ----------

  /// <summary>
  /// Follows type synonyms, subset types other than the arrow types, and replacements.
  /// </summary>
  private Type Expand(Type type) {
    while (true) {
      type = type.NormalizeExpandKeepConstraints();
      if (type is not UserDefinedType { ResolvedClass: { } decl and not TypeParameter }) {
        return type;
      }
      if (decl is SubsetTypeDecl subsetType && !IsArrowSubsetType(decl)) {
        type = subsetType.RhsWithArgumentIgnoringScope(type.TypeArgs);
      } else if (Replacement(decl) is var replacement && replacement != decl) {
        type = new UserDefinedType(type.Origin, replacement.Name, replacement, type.TypeArgs);
      } else {
        return type;
      }
    }
  }

  private static bool IsArrowSubsetType(TopLevelDecl decl) {
    return ArrowType.IsPartialArrowTypeName(decl.Name) || ArrowType.IsTotalArrowTypeName(decl.Name);
  }

  /// <summary>
  /// A string that identifies a type.
  /// </summary>
  private string Key(Type type) {
    type = type.Normalize();
    var head = type.GetType().Name;
    if (type is UserDefinedType { ResolvedClass: { } decl }) {
      declarationIds.TryAdd(decl, declarationIds.Count);
      head = declarationIds[decl].ToString();
    } else if (type.TypeArgs.Count == 0) {
      head = type.ToString();
    }
    return $"{head}<{string.Join(",", type.TypeArgs.Select(Key))}>";
  }

  /// <summary>
  /// Looks in the values of type "type", when they are stored in "place", for functions that can reach themselves. Returns
  /// what is wrong with such a value, or null. Records the place of the values of each type parameter that "type" mentions.
  /// If "hostArgument" is not null, it gives one type argument of the objects of "place.Host" that store the values.
  /// </summary>
  private string? FindFunction(Place place, Type type, (int Index, Type Type)? hostArgument = null) {
    string? problem = null;
    var isIncomplete = false;
    var visited = new HashSet<(string, bool)>();
    // For each declaration whose components are being visited, the size of its type arguments
    var expanding = new Dictionary<(TopLevelDecl, bool), int>();
    Visit(type, place.IsArgument);
    if (problem == null && isIncomplete && hostArgument != null) {
      // An instance of the host may have been left out, so look for any instance
      return FindFunction(place, type);
    }
    return problem;

    void Visit(Type t, bool isArgument) {
      t = Expand(t);
      if (t is not UserDefinedType { ResolvedClass: { } decl }) {
        t.TypeArgs.ForEach(typeArg => Visit(typeArg, isArgument));
        return;
      }
      if (decl is TypeParameter parameter) {
        if (parameterPlaces.Add((parameter, new Place(place.Host, isArgument)))) {
          newParameterPlaces.Enqueue((parameter, new Place(place.Host, isArgument)));
        }
        return;
      }
      if (problem != null || !visited.Add((Key(t), isArgument))) {
        return;
      }
      if (decl is ArrowTypeDecl || IsArrowSubsetType(decl)) {
        if (decl is ArrowTypeDecl) {
          problem = "may contain a function that reads the heap";
        }
        foreach (var argument in t.TypeArgs.SkipLast(1)) {
          Visit(argument, isArgument || place.Host != null);
        }
        Visit(t.TypeArgs.Last(), isArgument);
        return;
      }
      if (decl is TraitDecl trait) {
        if (isArgument && trait.IsObjectTrait) {
          ReachesHost();
        }
        foreach (var implementer in implementers.GetValueOrDefault(trait) ?? []) {
          // The type arguments that the trait does not determine remain type parameters, whose instantiations are all visited
          var typeArgs = implementer.TypeArgs.ConvertAll(tp => (Type)new UserDefinedType(tp));
          for (var i = 0; i < trait.TypeArgs.Count; i++) {
            if (implementer.ParentFormalTypeParametersToActuals[trait.TypeArgs[i]].AsTypeParameter is { } tp && implementer.TypeArgs.Contains(tp)) {
              typeArgs[implementer.TypeArgs.IndexOf(tp)] = t.TypeArgs[i];
            }
          }
          VisitComponents(implementer, typeArgs, isArgument);
        }
        return;
      }
      VisitComponents(decl, t.TypeArgs, isArgument);
    }

    void ReachesHost() {
      problem ??= place.IsArgument
        ? $"may lead such a function to the '{place.Host!.Name}' object that contains it"
        : $"may contain a function that can get from an argument to the '{place.Host!.Name}' object that contains the function";
    }

    void VisitComponents(TopLevelDecl decl, List<Type> typeArgs, bool isArgument) {
      if (decl is ClassLikeDecl) {
        if (!isArgument) {
          // What an object contains is checked where it is stored in that object
          return;
        }
        if (decl == place.Host && (hostArgument is not { } argument || MayBeEqual(typeArgs[argument.Index], argument.Type))) {
          ReachesHost();
          return;
        }
      }
      // Do not visit larger and larger instantiations of a declaration that mentions itself. All they add is their type arguments.
      var size = typeArgs.Sum(Size);
      var isNested = expanding.TryGetValue((decl, isArgument), out var outerSize);
      if (isNested && size > outerSize) {
        isIncomplete = true;
        typeArgs.ForEach(typeArg => Visit(typeArg, isArgument || place.Host != null));
        return;
      }
      expanding[(decl, isArgument)] = size;
      var substitution = TypeParameter.SubstitutionMap(decl.TypeArgs, typeArgs);
      if (decl is DatatypeDecl datatype) {
        foreach (var formal in datatype.Ctors.SelectMany(ctor => ctor.Formals)) {
          Visit(formal.Type.Subst(substitution), isArgument);
        }
      } else if (decl is NewtypeDecl newtype) {
        Visit(newtype.BaseType!.Subst(substitution), isArgument);
      }
      if (decl is TopLevelDeclWithMembers withMembers) {
        foreach (var field in withMembers.Members.Concat(withMembers.InheritedMembers).OfType<ConstantField>()) {
          Visit(field.Type.Subst(withMembers.ParentFormalTypeParametersToActuals).Subst(substitution), isArgument);
        }
      }
      if (isNested) {
        expanding[(decl, isArgument)] = outerSize;
      } else {
        expanding.Remove((decl, isArgument));
      }
    }
  }

  /// <summary>
  /// Whether two type arguments may be the same type. Type parameters, abstract types, and traits can stand for others.
  /// </summary>
  private bool MayBeEqual(Type a, Type b) {
    a = Expand(a);
    b = Expand(b);
    if (IsUnknown(a) || IsUnknown(b)) {
      return true;
    }
    var mayHaveSameHead = (a, b) switch {
      (UserDefinedType { ResolvedClass: var declA }, UserDefinedType { ResolvedClass: var declB }) =>
        declA == declB || (a.IsArrowType && b.IsArrowType),
      (BasicType, BasicType) => a.Equals(b),
      _ => a.GetType() == b.GetType()
    };
    return mayHaveSameHead && a.TypeArgs.Count == b.TypeArgs.Count && a.TypeArgs.Zip(b.TypeArgs).All(pair => MayBeEqual(pair.First, pair.Second));

    static bool IsUnknown(Type type) {
      return type is UserDefinedType { ResolvedClass: TypeParameter or AbstractTypeDecl or TraitDecl } or ArtificialType;
    }
  }

  private int Size(Type type) {
    return 1 + Expand(type).TypeArgs.Sum(Size);
  }
}
