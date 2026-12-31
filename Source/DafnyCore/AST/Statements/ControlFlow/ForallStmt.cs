using System.Collections.Generic;
using System.Diagnostics.Contracts;
using System.Linq;
using Dafny.Auditor;

namespace Dafny;

public class ForallStmt : Statement, ICloneable<ForallStmt>, ICanFormat {
  public List<BoundVar> BoundVars;  // note, can be the empty list, in which case Range denotes "true"
  public Expression Range;  // mostly readonly, except that it may in some cases be updated during resolution to conjoin the precondition of the call in the body
  public List<AttributedExpression> Ens;
  public Statement? Body;
  [FilledInDuringResolution]
  public List<Expression>? EffectiveEnsuresClauses;   // filled in by ForallStmtRewriter, which visits only the specifications and bodies of methods and functions
  public bool CanConvert = true; //  can convert to ForallExpressions

  [FilledInDuringResolution] public List<BoundedPool?>? Bounds;
  // invariant: if successfully resolved, Bounds.Count == BoundVars.Count;
  /// <summary>
  /// The order in which the compiled code enumerates "BoundVars", as indices into it, or null for the order given.
  /// </summary>
  [FilledInDuringResolution] public List<int>? EnumerationOrder;

  /// <summary>
  /// Assign means there are no ensures clauses and the body consists of one update statement,
  ///   either to an object field or to an array.
  /// Call means there are no ensures clauses and the body consists of a single call to a (presumably
  ///   ghost, but non-ghost is also allowed) method with no out-parameters and an empty modifies
  ///   clause.
  /// Proof means there is at least one ensures clause, and the body consists of any (presumably ghost,
  ///   but non-ghost is also allowed) code without side effects on variables (including fields and array
  ///   elements) declared outside the body itself.
  /// Notes:
  /// * More kinds may be allowed in the future.
  /// * One could also allow Call to call non-ghost methods without side effects.  However, that
  ///   would seem pointless in the program, so they are disallowed (to avoid any confusion that
  ///   such use of the forall statement might actually have a point).
  /// * One could allow Proof even without ensures clauses that "export" what was learned.
  ///   However, that might give the false impression that the body is nevertheless exported.
  /// </summary>
  public enum BodyKind { Assign, Call, Proof }
  [FilledInDuringResolution] public BodyKind Kind;

  [ContractInvariantMethod]
  void ObjectInvariant() {
    Contract.Invariant(BoundVars.Count != 0 || LiteralExpr.IsTrue(Range));
  }

  public ForallStmt Clone(Cloner cloner) {
    return new ForallStmt(cloner, this);
  }

  public ForallStmt(Cloner cloner, ForallStmt original) : base(cloner, original) {
    BoundVars = original.BoundVars.ConvertAll(bv => cloner.CloneBoundVar(bv, false));
    Range = cloner.CloneExpr(original.Range);
    Ens = original.Ens.Select(cloner.CloneAttributedExpr).ToList();
    Body = cloner.CloneStmt(original.Body, false);
    Attributes = cloner.CloneAttributes(original.Attributes);

    if (cloner.CloneResolvedFields) {
      Bounds = original.Bounds?.ConvertAll(bp => bp?.Clone(cloner));
      EnumerationOrder = original.EnumerationOrder;
      Kind = original.Kind;
      EffectiveEnsuresClauses = original.EffectiveEnsuresClauses?.Select(cloner.CloneExpr).ToList();
    }
  }

  public ForallStmt(IOrigin origin, List<BoundVar> boundVars, Attributes? attributes, Expression range, List<AttributedExpression> ens, Statement? body)
    : base(origin, attributes) {
    Contract.Requires(Cce.NonNullElements(boundVars));
    Contract.Requires(boundVars.Count != 0 || LiteralExpr.IsTrue(range));
    Contract.Requires(Cce.NonNullElements(ens));
    BoundVars = boundVars;
    Range = range;
    Ens = ens;
    Body = body;
  }

  public Statement? S0 {
    get {
      // dig into Body to find a single statement
      Statement? s = Body;
      while (true) {
        if (s is BlockStmt { Body: { Count: 1 } } block) {
          s = block.Body[0];
          // dig further into s
        } else if (s is AssignStatement update) {
          if (update.ResolvedStatements?.Count == 1) {
            s = update.ResolvedStatements[0];
            // dig further into s
          } else {
            return s;
          }
        } else {
          return s;
        }
      }
    }
  }

  public override IEnumerable<Statement> SubStatements {
    get {
      if (Body != null) {
        yield return Body;
      }
    }
  }

  public override IEnumerable<Expression> NonSpecificationSubExpressions {
    get {
      foreach (var e in base.NonSpecificationSubExpressions) {
        yield return e;
      }

      yield return Range;
    }
  }
  public override IEnumerable<Expression> SpecificationSubExpressions {
    get {
      foreach (var e in base.SpecificationSubExpressions) {
        yield return e;
      }
      foreach (var ee in Ens) {
        foreach (var e in Attributes.SubExpressions(ee.Attributes)) { yield return e; }
        yield return ee.E;
      }

      if (EffectiveEnsuresClauses != null) {
        foreach (var e in EffectiveEnsuresClauses) {
          yield return e;
        }
      }
    }
  }

  public override IEnumerable<Assumption> Assumptions(Declaration decl) {
    if (Body is null) {
      yield return new Assumption(decl, Origin, AssumptionDescription.ForallWithoutBody);
    }
  }

  public ForallExpr ProofQuantifier() {
    var term = Ens.Count != 0 ? Ens[0].E : Expression.CreateBoolLiteral(new AutoGeneratedOrigin(Origin), true);
    for (int i = 1; i < Ens.Count; i++) {
      term = new BinaryExpr(Ens[i].Origin, BinaryExpr.ResolvedOpcode.And, term, Ens[i].E);
    }

    return new ForallExpr(Origin, BoundVars, Range, term, Attributes) {
      Type = Type.Bool, // resolve here
      Bounds = Bounds
    };
  }

  public List<BoundVar> UncompilableBoundVars() {
    var v = BoundedPool.PoolVirtues.Finite | BoundedPool.PoolVirtues.Enumerable;
    return BoundedPool.MissingBounds(BoundVars, Bounds, v);
  }

  public bool SetIndent(int indentBefore, TokenNewIndentCollector formatter) {
    formatter.SetIndentLikeLoop(OwnedTokens, Body, indentBefore);
    formatter.Visit(Range, indentBefore + formatter.SpaceTab);
    foreach (var ens in Ens) {
      formatter.SetAttributedExpressionIndentation(ens, indentBefore + formatter.SpaceTab);
    }

    formatter.SetClosingIndentedRegion(EndToken, indentBefore);
    return false;
  }

  public override void ResolveGhostness(ModuleResolver resolver, ErrorReporter reporter, bool mustBeErasable,
    ICodeContext codeContext, string? proofContext,
    bool allowAssumptionVariables, bool inConstructorInitializationPhase) {
    IsGhost = mustBeErasable || Kind != BodyKind.Assign || ExpressionTester.UsesSpecFeatures(Range);
    if (proofContext != null && Kind == BodyKind.Assign) {
      reporter.Error(MessageSource.Resolver, ResolutionErrors.ErrorId.r_no_aggregate_heap_update_in_proof, this, $"{proofContext} is not allowed to perform an aggregate heap update");
    } else if (Body != null) {
      Body.ResolveGhostness(resolver, reporter, IsGhost, codeContext,
        Kind == BodyKind.Assign ? proofContext : "a forall statement", allowAssumptionVariables, inConstructorInitializationPhase);
    }
    IsGhost = IsGhost || Body == null || Body.IsGhost;

    if (!IsGhost) {
      // Since we've determined this is a non-ghost forall statement, we now check that the bound variables have compilable bounds.
      var uncompilableBoundVars = UncompilableBoundVars();
      if (uncompilableBoundVars.Count != 0) {
        foreach (var bv in uncompilableBoundVars) {
          reporter.Error(MessageSource.Resolver, ResolutionErrors.ErrorId.r_unknown_bounds_for_forall, this, "forall statements in non-ghost contexts must be compilable, but Dafny's heuristics can't figure out how to produce or compile a bounded set of values for '{0}'", bv.Name);
        }
      }

      // If there were features in the range that are treated differently in ghost and non-ghost
      // contexts, make sure they get treated for non-ghost use.
      ExpressionTester.CheckIsCompilable(resolver, reporter, Range, codeContext);
    }
  }
}
