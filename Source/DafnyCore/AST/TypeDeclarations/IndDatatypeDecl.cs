using System.Collections.Generic;
using System.Diagnostics.Contracts;
using System.Linq;

namespace Microsoft.Dafny;

public class IndDatatypeDecl : DatatypeDecl {
  public override string WhatKind { get { return "datatype"; } }
  [FilledInDuringResolution] public DatatypeCtor? GroundingCtor; // set during resolution (possibly to null)

  public override DatatypeCtor GetGroundingCtor() {
    return GroundingCtor ?? Ctors.FirstOrDefault(ctor => ctor.IsGhost, Ctors[0]);
  }

  private bool[]? typeParametersUsedInConstructionByGroundingCtor;

  public bool[] TypeParametersUsedInConstructionByGroundingCtor {
    get {
      if (typeParametersUsedInConstructionByGroundingCtor == null) {
        typeParametersUsedInConstructionByGroundingCtor = new bool[TypeArgs.Count];
        for (var i = 0; i < typeParametersUsedInConstructionByGroundingCtor.Length; i++) {
          typeParametersUsedInConstructionByGroundingCtor[i] = true;
        }
      }
      return typeParametersUsedInConstructionByGroundingCtor;
    }
    set {
      typeParametersUsedInConstructionByGroundingCtor = value;
    }
  }

  private bool[]? typeParametersNeededByGroundingCtor;

  /// <summary>
  /// The type parameters that must be nonempty for the grounding constructor to give a value. Unlike
  /// TypeParametersUsedInConstructionByGroundingCtor, which the compilers use, they include type parameters whose values
  /// are not needed, such as those in a ghost tuple component or in a type argument that a newtype or abstract type
  /// requires to be nonempty.
  /// </summary>
  public bool[] TypeParametersNeededByGroundingCtor {
    get => typeParametersNeededByGroundingCtor ??= Enumerable.Repeat(true, TypeArgs.Count).ToArray();
    set => typeParametersNeededByGroundingCtor = value;
  }

  public enum ES { NotYetComputed, Never, ConsultTypeArguments }
  public ES EqualitySupport = ES.NotYetComputed;

  [SyntaxConstructor]
  public IndDatatypeDecl(IOrigin origin, Name nameNode, ModuleDefinition? enclosingModuleDefinition, List<TypeParameter> typeArgs,
    [Captured] List<DatatypeCtor> ctors, List<Type> traits, List<MemberDecl> members, Attributes? attributes, bool isRefining)
    : base(origin, nameNode, enclosingModuleDefinition, typeArgs, ctors, traits, members, attributes, isRefining) {
    Contract.Requires(Cce.NonNullElements(typeArgs));
    Contract.Requires(Cce.NonNullElements(ctors));
    Contract.Requires(Cce.NonNullElements(members));
    Contract.Requires((isRefining && ctors.Count == 0) || (!isRefining && 1 <= ctors.Count));
  }

  public override bool AcceptThis => true;
}