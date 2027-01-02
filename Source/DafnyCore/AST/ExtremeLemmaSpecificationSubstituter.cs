using System.Collections.Generic;
using System.Linq;

namespace Dafny;

/// <summary>
/// The ExtremeLemmaSpecificationSubstituter clones the precondition (or postcondition) declared
/// on a least (resp. greatest) lemma, but replaces the calls and equalities in "coConclusions"
/// with corresponding prefix versions.  The resulting expression is then appropriate to be a
/// precondition (resp. postcondition) of the least (resp. greatest) lemma's corresponding prefix lemma.
/// It is assumed that the source expression has been resolved.  The resulting expression is then resolved, too.
/// Its types must not be inferred anew, because the two lemmas have to agree on them.
/// </summary>
class ExtremeLemmaSpecificationSubstituter : Substituter {
  readonly bool isCoContext;
  readonly ISet<Expression> friendlyCalls;
  readonly Expression k;
  readonly ErrorReporter reporter;
  public ExtremeLemmaSpecificationSubstituter(ISet<Expression> friendlyCalls, ExtremeLemma lemma, ErrorReporter reporter, SystemModuleManager systemModuleManager, bool isCoContext)
    : base(null,
      lemma.Ins.Zip(lemma.PrefixLemma.Ins.Skip(1)).ToDictionary(p => (IVariable)p.First, p => (Expression)new IdentifierExpr(p.Second.Origin, p.Second)),
      TypeParameter.SubstitutionMap(lemma.TypeArgs, lemma.PrefixLemma.TypeArgs.ConvertAll(tp => (Type)new UserDefinedType(tp))), null, systemModuleManager) {
    this.isCoContext = isCoContext;
    this.friendlyCalls = friendlyCalls;
    this.k = new IdentifierExpr(lemma.PrefixLemma.K.Origin, lemma.PrefixLemma.K);
    this.reporter = reporter;
  }
  public override Expression Substitute(Expression expr) {
    if (expr is ConcreteSyntaxExpression) {
      var e = (ConcreteSyntaxExpression)expr;
      var r = Substitute(e.Resolved);
      if (e is ApplySuffix { Lhs: NameSegment { OptTypeArguments: null } } && r is ApplySuffix { Lhs: ExprDotName name }) {
        name.OptTypeArguments = null; // print the call as it was written
      }
      return r;
    } else if (expr is FunctionCallExpr) {
      var e = (FunctionCallExpr)expr;
      if (friendlyCalls.Contains(e)) {
        ReportPrefixVersion(e, e.Name);
        var call = (FunctionCallExpr)base.Substitute(e).Resolved;
        return Expression.WrapResolvedCall(((ExtremePredicate)e.Function).CreatePrefixPredicateCall(call, k), SystemModuleManager);
      }
    } else if (expr is StaticReceiverExpr { Type: UserDefinedType { ResolvedClass: ClassLikeDecl } type } receiver) {
      // print the receiver as "C", not as "C?"
      type = UserDefinedType.CreateNonNullTypeIfReferenceType(type);
      return base.Substitute(new StaticReceiverExpr(receiver.Origin, type, receiver.IsImplicit) { Type = type });
    } else if (expr is BinaryExpr && isCoContext) {
      var e = (BinaryExpr)expr;
      if ((e.ResolvedOp == BinaryExpr.ResolvedOpcode.EqCommon || e.ResolvedOp == BinaryExpr.ResolvedOpcode.NeqCommon) && friendlyCalls.Contains(e)) {
        var op = e.ResolvedOp == BinaryExpr.ResolvedOpcode.EqCommon ? TernaryExpr.Opcode.PrefixEqOp : TernaryExpr.Opcode.PrefixNeqOp;
        var A = Substitute(e.E0);
        var B = Substitute(e.E1);
        var teq = new TernaryExpr(e.Origin, op, k, A, B) { Type = Type.Bool };
        var opString = op == TernaryExpr.Opcode.PrefixEqOp ? "==" : "!=";
        ReportPrefixVersion(e, opString);
        return teq;
      }
    }
    return base.Substitute(expr);
  }
  void ReportPrefixVersion(Expression expr, string name) {
    reporter.Info(MessageSource.Cloner, expr.Origin, $"{name}#[{Printer.ExprToString(reporter.Options, k)}]");
  }
}
