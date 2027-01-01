using System.Collections.Generic;

namespace Dafny;

public abstract class TypeRhs : AssignmentRhs {

  [FilledInDuringResolution] public PreType? PreType = null!;
  [FilledInDuringResolution] public Type Type = null!;
  public bool WasResolved => Type != null;

  [SyntaxConstructor]
  protected TypeRhs(IOrigin origin, Attributes? attributes = null) : base(origin, attributes) {
  }

  protected TypeRhs(Cloner cloner, TypeRhs original)
    : base(cloner, original) {

    if (cloner.CloneResolvedFields) {
      Type = cloner.CloneType(original.Type);
    }
  }

  public IOrigin Start => Origin;


  public override IEnumerable<Statement> PreResolveSubStatements => [];
}