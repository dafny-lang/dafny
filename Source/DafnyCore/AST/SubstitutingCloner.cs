using System.Collections.Generic;
using System.Diagnostics.CodeAnalysis;

namespace Microsoft.Dafny;

class SubstitutingCloner : Cloner {
  private readonly Dictionary<IVariable, IVariable> substitutions;

  public SubstitutingCloner(Dictionary<IVariable, IVariable> substitutions, bool cloneResolvedFields)
    : base(false, cloneResolvedFields) {
    this.substitutions = substitutions;
  }

  [return: NotNullIfNotNull(nameof(expr))]
  public override Expression? CloneExpr(Expression? expr) {
    if (expr is IdentifierExpr identifierExpr) {
      if (substitutions.TryGetValue(identifierExpr.Var, out var variableReplacement)) {
        // TODO consider using the code from Substituter
        return new IdentifierExpr(expr.Origin, variableReplacement);
      }
    }

    return base.CloneExpr(expr);
  }
}