using System.Collections.Generic;
using System.Linq;

namespace Microsoft.Dafny {
  /// <summary>
  /// A refining module assumes the inherited assertions of a body to which it adds statements, unless an added
  /// statement may change state that the inherited code depends on. RefinementTransformer rejects some of these
  /// statements, but not all.
  /// </summary>
  public partial class BoogieGenerator {
    private readonly Dictionary<Statement, bool> refinementChangesState = new();

    /// <summary>
    /// Whether proof obligations of code inherited from a refined module are checked in the current code context,
    /// rather than assumed on the grounds that the refined module already checked them.
    /// </summary>
    private bool MustReverifyInheritedCode =>
      codeContext is { MustReverify: true } || RefinementChangesState(codeContext);

    /// <summary>
    /// Whether the module of "callable" adds a statement to an inherited body that may change state that the
    /// inherited code can depend on: the heap, the allocated objects, the _new field of an iterator, or, for a loop
    /// without a body, any variable.
    /// </summary>
    private bool RefinementChangesState(ICallable callable) {
      (Statement body, IEnumerable<AttributedExpression> postconditions) = callable switch {
        MethodOrConstructor method => (method.Body, method.Ens),
        IteratorDecl iter => (iter.Body, iter.Ensures.Concat(iter.YieldEnsures)),
        _ => ((Statement)null, (IEnumerable<AttributedExpression>)null)
      };
      if (body == null) {
        return false;
      }
      if (!refinementChangesState.TryGetValue(body, out var result)) {
        var module = callable.EnclosingModule;
        var statements = body.DescendantsAndSelf;
        // The inherited body may be empty. Then only the inherited postconditions are assumed.
        if (statements.Any(statement => statement.Origin.IsInherited(module)) ||
            postconditions.Any(ensures => ensures.E.Origin.IsInherited(module))) {
          var added = statements.Where(statement => !statement.Origin.IsInherited(module)).ToList();
          result = added.Any(statement => MayChangeInheritedState(statement, module)) ||
                   (added.SelectMany(AssignedHeapLocations).Any() && MayObserveAddedFields(callable, module));
        }
        refinementChangesState.Add(body, result);
      }
      return result;
    }

    /// <summary>
    /// Whether "statement" itself, apart from its substatements, may change state that inherited code can depend on.
    /// Two effects are left out: assignments to local variables and out-parameters, which RefinementTransformer
    /// checks, and assignments to the fields that "module" adds, for which see MayObserveAddedFields.
    /// </summary>
    private static bool MayChangeInheritedState(Statement statement, ModuleDefinition module) {
      return statement switch {
        SingleAssignStmt { Rhs: TypeRhs } => true,
        CallStmt { Method.AllowsAllocation: true } => true,
        ModifyStmt { Body: null } => true,
        // A loop without a body stands for any change to its modifies clause and to the variables that it mentions.
        OneBodyLoopStmt { Body: null } => true,
        // The resolver rejects only the assignments to fields that the refined module declares.
        _ => AssignedHeapLocations(statement).Any(lhs => !IsAddedField(lhs, module))
      };
    }

    private static IEnumerable<Expression> AssignedHeapLocations(Statement statement) {
      IEnumerable<Expression> lhss = statement switch {
        SingleAssignStmt assign => [assign.Lhs],
        AssignSuchThatStmt assign => assign.Lhss,
        CallStmt call => call.Lhs,
        _ => []
      };
      return lhss.Select(lhs => lhs.Resolved).Where(lhs => lhs is not IdentifierExpr);
    }

    private static bool IsAddedField(Expression lhs, ModuleDefinition module) {
      return lhs is MemberSelectExpr { Member: Field field and not SpecialField } &&
             field.EnclosingClass.EnclosingModuleDefinition == module && !field.Origin.IsInherited(module);
    }

    /// <summary>
    /// Whether the inherited code of "callable" may depend on fields that "module" adds to inherited types. It cannot
    /// name them, so it can only do so through a function that the refining module declares anew or gives a body, a
    /// function without a body, a function value, or "unchanged".
    /// </summary>
    private bool MayObserveAddedFields(ICallable callable, ModuleDefinition module) {
      // A yield has more conditions than its expressions show.
      if (callable is not MethodOrConstructor method) {
        return true;
      }
      var visitor = new AddedFieldObserver(module);
      visitor.Visit(method, false);
      return visitor.Found;
    }

    /// <summary>
    /// Looks for something that may depend on fields that "module" adds. The state of the visitor is whether the
    /// visited part is inherited code, or part of what inherited code calls.
    /// </summary>
    private class AddedFieldObserver(ModuleDefinition module) : TopDownVisitor<bool> {
      public bool Found { get; private set; }
      private readonly HashSet<Declaration> visited = [];

      protected override bool VisitOneExpr(Expression expr, ref bool inherited) {
        inherited = inherited || expr.Origin.IsInherited(module);
        if (inherited) {
          switch (expr) {
            case UnchangedExpr:
              Found = true;
              break;
            case ApplyExpr apply:
              Found = Found || !apply.Function.Type.IsArrowTypeWithoutReadEffects;
              break;
            case SeqConstructionExpr construction:
              Found = Found || !construction.Initializer.Type.IsArrowTypeWithoutReadEffects;
              break;
            case FunctionCallExpr call:
              VisitFunction(call.Function);
              break;
            case MemberSelectExpr { Member: Function function }:
              VisitFunction(function);
              break;
          }
        }
        return !Found;
      }

      protected override bool VisitOneStmt(Statement stmt, ref bool inherited) {
        inherited = inherited || stmt.Origin.IsInherited(module);
        // The preconditions and frames of a call are checked at the call.
        if (inherited && stmt is CallStmt { Method: var method } && visited.Add(method)) {
          Visit(method.Req, true);
          Visit(method.Reads.Expressions, true);
          Visit(method.Mod.Expressions, true);
          Visit(method.Decreases.Expressions, true);
        }
        return !Found;
      }

      private void VisitFunction(Function function) {
        var owner = function.EnclosingClass;
        if (function.Body == null && owner.EnclosingModuleDefinition.Name == "_System") {
          // The members of the arrow types, such as "reads", depend on the function value.
          Found = Found || owner is not ValuetypeDecl || owner is ArrowTypeDecl;
        } else if (function is not TwoStateFunction && function.Reads.Expressions.Count == 0) {
          // It cannot read any field.
        } else if (function.Body == null ||
                   (owner.EnclosingModuleDefinition == module && !function.Origin.IsInherited(module))) {
          Found = true;
        } else if (visited.Add(function)) {
          Visit(function.Req, true);
          Visit(function.Reads.Expressions, true);
          Visit(function.Decreases.Expressions, true);
          Visit(function.Body, true);
        }
      }
    }
  }
}
