using System.Collections.Generic;
using System.Diagnostics.Contracts;
using System.Linq;
using Microsoft.Boogie;
using Bpl = Microsoft.Boogie;

namespace Microsoft.Dafny;

// Boxes of the newtypes that extend traits, under --general-traits=full.
//
// A newtype value has the Boogie representation of its base type, and a value of a non-reference trait is a Box. If the
// box of a newtype value were the box of its base value, then "5 as MyInt" and "5 as YourInt" would be the same trait
// value. But a type test tells them apart at run time, and they may override the members of the trait differently.
//
// So, the box of a value of a newtype that extends a trait, called a nominal newtype here, records the newtype:
//
//     box of v as MyInt  ==  $NewtypeBox(Tag(Tclass.MyInt()), box of v as the base type of MyInt)
//
// Every Box that holds a value of a type has this one form for the type: trait values, elements of collections, heap
// locations, arguments of functions, and values of type parameters. A subset type, or a newtype that extends no trait,
// adds nothing to the box of its base type, but its base type may be nominal, so the whole chain of base types counts
// (see CarriesNewtypeTag). An unboxed value is represented as before.
//
// Some nominal newtypes are based on a type that is itself modeled as a box, like "newtype Wrap<T> extends Tr = T".
// The representation of a value of such a type is its box, with the tag. Thus, a conversion between Wrap<T> and T adds or
// removes the tag.
//
// Justification of the axioms: Interpret the boxes made by $NewtypeBox as pairs of a TyTag and a Box, disjoint from the
// other boxes. The two projections are those of the pair, so $NewtypeBox is injective. A pair is in a type only if its
// tag is that of the type, so $IsBox($Box(v), t) and $Is(v, t) are both false if t carries a tag, and the
// $Is and $IsAlloc axioms of t are stated on the pairs. $Unbox is applied to the payload of a pair, never to the pair.
//
// The tag is the type constructor, without the type arguments. If a parameter of N is variant and A is a subtype of B,
// then a value of N<A> is also one of N<B>, and its box must not depend on which of these types it is boxed at.
public partial class BoogieGenerator {
  private const string NewtypeBoxFunctionName = "$NewtypeBox";
  private const string NewtypeBoxTagFunctionName = "$NewtypeBoxTag";
  private const string NewtypeBoxPayloadFunctionName = "$NewtypeBoxPayload";

  private bool NewtypesExtendTraits =>
    options.Get(CommonOptionBag.GeneralTraits) == CommonOptionBag.GeneralTraitsOptions.Full;

  /// <summary>
  /// The nominal newtypes in the chain of base types of "type", from the outside in.
  /// </summary>
  private List<UserDefinedType> NominalNewtypes(Type type) {
    var result = new List<UserDefinedType>();
    if (NewtypesExtendTraits) {
      type = type.NormalizeExpand();
      while (type is UserDefinedType { ResolvedClass: NewtypeDecl newtypeDecl } udt) {
        if (IsNominalNewtype(newtypeDecl)) {
          result.Add(udt);
        }
        type = newtypeDecl.RhsWithArgument(udt.TypeArgs).NormalizeExpand();
      }
    }
    return result;
  }

  private bool IsNominalNewtype(TopLevelDecl decl) => NewtypesExtendTraits && decl is NewtypeDecl { Traits.Count: > 0 };

  /// <summary>
  /// Whether the box of a value of "type" records a newtype.
  /// </summary>
  private bool CarriesNewtypeTag(Type type) => NewtypesExtendTraits && NominalNewtypes(type).Count != 0;

  /// <summary>
  /// The box of a value of the nominal newtype whose type term is "typeTerm", given the box of its value as one of the
  /// base type.
  /// </summary>
  private Bpl.Expr MkNewtypeBox(Bpl.IToken tok, Bpl.Expr typeTerm, Bpl.Expr payload) {
    DeclareNewtypeBoxes();
    return FunctionCall(tok, NewtypeBoxFunctionName, Predef.BoxType,
      FunctionCall(tok, "Tag", Predef.TyTag, typeTerm), payload);
  }

  private Bpl.Expr MkNewtypeBoxPayload(Bpl.IToken tok, Bpl.Expr box) {
    DeclareNewtypeBoxes();
    return FunctionCall(tok, NewtypeBoxPayloadFunctionName, Predef.BoxType, box);
  }

  private Bpl.Expr AddNewtypeTags(Bpl.IToken tok, Bpl.Expr box, IEnumerable<UserDefinedType> outsideIn) {
    foreach (var nominal in outsideIn.Reverse()) {
      box = MkNewtypeBox(tok, ClassTyCon(nominal, nominal.TypeArgs.ConvertAll(TypeToTy)), box);
    }
    return box;
  }

  private Bpl.Expr RemoveNewtypeTags(Bpl.IToken tok, Bpl.Expr box, int count) {
    for (var i = 0; i < count; i++) {
      box = MkNewtypeBoxPayload(tok, box);
    }
    return box;
  }

  /// <summary>
  /// Whether the values of two comparable types have the same representation, so that these can be compared without boxing.
  /// </summary>
  private bool HaveSameRepresentation(Type a, Type b) => ModeledAsBoxType(a) == ModeledAsBoxType(b);

  /// <summary>
  /// Converts the representation "r" of a value from "fromType" to "toType", where one of the types carries a newtype tag
  /// and one of them is modeled as a box.
  /// </summary>
  private Bpl.Expr ConvertNewtypeBox(Bpl.IToken tok, Bpl.Expr r, Type fromType, Type toType) {
    if (!ModeledAsBoxType(toType)) {
      return UnboxUnlessInherentlyBoxed(r, toType);
    }
    if (!ModeledAsBoxType(fromType)) {
      return BoxIfNecessary(tok, r, fromType);
    }
    if (!NormalizeToVerificationTypeRepresentation(fromType).Equals(NormalizeToVerificationTypeRepresentation(toType), true)) {
      // One of the types is a trait or a type parameter, whose values are the boxes of the other type
      return r;
    }
    return AddNewtypeTags(tok, RemoveNewtypeTags(tok, r, NominalNewtypes(fromType).Count), NominalNewtypes(toType));
  }

  /// <summary>
  /// Boxes "e", a value to be stored in a heap location of type "type". It may already be boxed.
  /// </summary>
  private Bpl.Expr BoxForHeap(Bpl.IToken tok, Bpl.Expr e, Type type) {
    return type != null && CarriesNewtypeTag(type) ? BoxIfNecessary(tok, e, type) : ApplyBox(tok, e);
  }

  /// <summary>
  /// For the type T of "decl", which carries a newtype tag, generate the counterpart of AddBoxUnboxAxiom:
  ///     axiom (forall args: Ty, bx: Box ::
  ///       { $IsBox(bx, T(args)) }
  ///       $IsBox(bx, T(args)) ==> bx == box of (unboxed value of bx));
  /// </summary>
  private void AddNewtypeBoxAxiom(TopLevelDecl decl) {
    var type = UserDefinedType.FromTopLevelDecl(decl.Origin, decl);
    if (!CarriesNewtypeTag(type)) {
      return;
    }
    var tok = decl.Origin;
    var args = MkTyParamBinders(decl.TypeArgs, out var argExprs);
    var typeTerm = ClassTyCon(decl, argExprs);
    var bxVar = BplBoundVar("bx", Predef.BoxType, out var bx);
    var nominals = NominalNewtypes(type);
    Bpl.Expr canonical = RemoveNewtypeTags(tok, bx, nominals.Count);
    if (!ModeledAsBoxType(type)) {
      canonical = FunctionCall(tok, BuiltinFunction.Box, null, FunctionCall(tok, BuiltinFunction.Unbox, TrType(type), canonical));
    }
    canonical = AddNewtypeTags(tok, canonical, nominals);
    var isBox = MkIs(bx, typeTerm, true);
    sink.AddTopLevelDeclaration(new Bpl.Axiom(tok,
      BplForall(args.Append(bxVar).ToList(), BplTrigger(isBox), BplImp(isBox, Bpl.Expr.Eq(bx, canonical))),
      "Box/unbox axiom for " + GetClassTyCon(decl)));
  }

  private Bpl.Program newtypeBoxesDeclaredIn;

  /// <summary>
  /// Declares $NewtypeBox and its projections, with their axioms, when the program first uses them.
  /// </summary>
  private void DeclareNewtypeBoxes() {
    if (ReferenceEquals(newtypeBoxesDeclaredIn, sink)) {
      return;
    }
    newtypeBoxesDeclaredIn = sink;
    var tok = Token.NoToken;
    void Declare(string name, Bpl.Type result, params Bpl.Type[] arguments) {
      sink.AddTopLevelDeclaration(new Bpl.Function(tok, name,
        arguments.Select(argument => (Variable)BplFormalVar(null, argument, true)).ToList(), BplFormalVar(null, result, false)));
    }
    Declare(NewtypeBoxFunctionName, Predef.BoxType, Predef.TyTag, Predef.BoxType);
    Declare(NewtypeBoxTagFunctionName, Predef.TyTag, Predef.BoxType);
    Declare(NewtypeBoxPayloadFunctionName, Predef.BoxType, Predef.BoxType);

    var vars = new List<Variable>();
    var tag = BplBoundVar("t", Predef.TyTag, vars);
    var payload = BplBoundVar("p", Predef.BoxType, vars);
    var box = FunctionCall(tok, NewtypeBoxFunctionName, Predef.BoxType, tag, payload);
    sink.AddTopLevelDeclaration(new Bpl.Axiom(tok, BplForall(vars, BplTrigger(box), BplAnd(
      Bpl.Expr.Eq(FunctionCall(tok, NewtypeBoxTagFunctionName, Predef.TyTag, box), tag),
      Bpl.Expr.Eq(FunctionCall(tok, NewtypeBoxPayloadFunctionName, Predef.BoxType, box), payload))), "$NewtypeBox projections"));
  }
}
