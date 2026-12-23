using System.Collections.Generic;
using System.Linq;

namespace Microsoft.Dafny;

public class IdentifierExpr : Expression, IHasReferences, ICloneable<IdentifierExpr> {
  public string Name;
  // Left oblivious because most of its many readers run after resolution has set it.
#nullable disable
  [FilledInDuringResolution] public IVariable Var;
#nullable restore

  public string DafnyName => Origin.line > 0 ? EntireRange.PrintOriginal() : Name;

  [SyntaxConstructor]
  public IdentifierExpr(IOrigin origin, string name)
    : base(origin) {
    Name = name;
  }
  /// <summary>
  /// Constructs a resolved IdentifierExpr.
  /// </summary>
  public IdentifierExpr(IOrigin origin, IVariable v)
    : base(origin) {
    Name = v.Name;
    Var = v;
    Type = v.Type;
  }

  public IdentifierExpr Clone(Cloner cloner) {
    return new IdentifierExpr(cloner, this);
  }

  public IdentifierExpr(Cloner cloner, IdentifierExpr original) : base(cloner, original) {
    Name = original.Name;

    if (cloner.CloneResolvedFields) {
      Var = cloner.CloneIVariable(original.Var, true);
    }
  }

  /// <summary>
  /// Returns whether or not "expr" is an IdentifierExpr for "variable".
  /// </summary>
  public static bool Is(Expression expr, IVariable variable) {
    return expr.Resolved is IdentifierExpr identifierExpr && identifierExpr.Var == variable;
  }

  public virtual IEnumerable<Reference> GetReferences() {
    return Enumerable.Repeat(new Reference(ReportingRange, Var), 1);
  }

  public override IEnumerable<INode> Children { get; } = Enumerable.Empty<Node>();
}

/// <summary>
/// An implicit identifier is used in the context of a ReturnStmt tacitly
/// assigning a value to a Method's out parameter.
/// </summary>
public class ImplicitIdentifierExpr : IdentifierExpr {
  public ImplicitIdentifierExpr(IOrigin origin, string name)
    : base(origin, name) { }

  /// <summary>
  /// Constructs a resolved implicit identifier.
  /// </summary>
  public ImplicitIdentifierExpr(IOrigin origin, IVariable v)
    : base(origin, v) { }

  public override bool IsImplicit => true;
}