using System.Collections.Generic;

namespace Microsoft.Dafny;

public class UnboxingCastExpr : Expression {  // an UnboxingCastExpr is used only as a temporary placeholding during translation
  public Expression E;
  public Type FromType;
  public Type ToType;

  public UnboxingCastExpr(Expression e, Type fromType, Type toType)
    : base(e.Origin) {
    E = e;
    FromType = fromType;
    ToType = toType;
  }

  public override IEnumerable<Expression> SubExpressions {
    get { yield return E; }
  }
}