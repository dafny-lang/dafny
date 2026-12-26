// Copyright by the contributors to the Dafny Project
// SPDX-License-Identifier: MIT
#nullable disable

using System.Collections.Generic;
using System.Linq;
using System.Text;
using System.Collections.ObjectModel;
using System.Diagnostics.Contracts;
using Microsoft.Boogie;
using Action = System.Action;

namespace Microsoft.Dafny.Triggers {
  internal class QuantifierCollector : TopDownVisitor<OldExpr/*?*/> {
    readonly ErrorReporter reporter;
    private readonly HashSet<Expression> quantifiers = [];
    // The trigger generator selects the triggers of a quantifier whose attributes allow splitting part by part, except
    // for a binding guard of an if statement or expression, an existential made for a :|, and one in a prefix
    // declaration. A binding guard can occur elsewhere too, as in the precondition that {:autoReq} adds for it, so the
    // collector decides once it has visited every declaration.
    private readonly HashSet<Expression> unsplit = [];
    private readonly List<(ComprehensionExpr Comprehension, bool MaySplit)> comprehensions = [];
    internal bool InPrefixDeclaration { get; set; }
    internal readonly Dictionary<Expression, HashSet<OldExpr>> exprsInOldContext = new Dictionary<Expression, HashSet<OldExpr>>();

    private readonly List<Action> ActionsOnSelectedTriggers = new();

    public QuantifierCollector(ErrorReporter reporter) {
      Contract.Requires(reporter != null);
      this.reporter = reporter;
    }

    public void ApplyPostActions() {
      foreach (var action in ActionsOnSelectedTriggers) {
        action();
      }
    }

    private void AddComprehension(ComprehensionExpr comprehensionExpr, bool maySplit) {
      quantifiers.Add(comprehensionExpr);
      comprehensions.Add((comprehensionExpr, maySplit));
    }

    internal List<ComprehensionTriggerGenerator> QuantifierCollections() {
      return comprehensions.ConvertAll(c => new ComprehensionTriggerGenerator(c.Comprehension,
        c.MaySplit && !unsplit.Contains(c.Comprehension)
          ? QuantifierSplitter.Conjuncts((QuantifierExpr)c.Comprehension)
          : [c.Comprehension],
        reporter));
    }

    protected override bool VisitOneExpr(Expression expr, ref OldExpr/*?*/ enclosingOldContext) {
      if (expr is ITEExpr { IsBindingGuard: true } iteExpr) {
        unsplit.Add(iteExpr.Test);
      }
      if (expr is LetExpr { Exact: false } letExpr) {
        // create a corresponding exists quantifier
        Contract.Assert(letExpr.RHSs.Count == 1); // let-such-that expressions have exactly 1 RHS
        // Note, trigger selection adds some attributes. These will remain in the following exists expression. They
        // make it back to the letExpr via the ActionsOnSelectedTriggers below.
        var existsExpr = new ExistsExpr(letExpr.Origin, letExpr.BoundVars.ToList(), null, letExpr.RHSs[0],
          new Attributes("_delayTriggerWarning", new List<Expression>(), letExpr.Attributes)) {
          Type = Type.Bool
        };

        ActionsOnSelectedTriggers.Add(() => {
          letExpr.Attributes = existsExpr.Attributes;
        });
        unsplit.Add(existsExpr);
        expr = existsExpr;
      }

      // only consider quantifiers that are not empty (Bound.Vars.Count > 0), and none whose parts another module
      // selected triggers for, as in a copy that {:autoReq} or a forall statement makes
      if (expr is ComprehensionExpr e && e.BoundVars.Count > 0 && !quantifiers.Contains(e) &&
          !(e is QuantifierExpr selected && QuantifierSplitter.HasParts(selected))) {
        if (e is SetComprehension or MapComprehension) {
          AddComprehension(e, false);
        } else if (e is QuantifierExpr quantifier) {
          AddComprehension(quantifier, !InPrefixDeclaration && QuantifierSplitter.AllowsSplitting(quantifier));
        }
      }

      if (expr is OldExpr oldExpr) {
        enclosingOldContext = oldExpr;
      } else if (enclosingOldContext != null) { // FIXME be more restrictive on the type of stuff that we annotate
        // Add the association (expr, oldContext) to exprsInOldContext. However, due to chaining expressions,
        // expr may already be a key in exprsInOldContext.
        if (exprsInOldContext.TryGetValue(expr, out var prevValue)) {
          prevValue.Add(enclosingOldContext);
        } else {
          var single = new HashSet<OldExpr>() { enclosingOldContext };
          exprsInOldContext.Add(expr, single);
        }
      }

      return true;
    }

    protected override bool VisitOneStmt(Statement stmt, ref OldExpr/*?*/ st) {
      if (stmt is IfStmt { IsBindingGuard: true } ifStmt) {
        unsplit.Add(ifStmt.Guard);
      }
      if (stmt is ForallStmt { EffectiveEnsuresClauses: { } effectiveEnsuresClauses }) {
        foreach (var expr in effectiveEnsuresClauses) {
          VisitOneExpr(expr, ref st);
        }
      } else if (stmt is AssignSuchThatStmt { AssumeToken: null } assignSuchThatStmt) {
        // Create a corresponding exists quantifier. Annoyingly, an ExistsExpr uses BoundVar's whereas the variables
        // in the AssignSuchThatStmt are IVariable's, so we have to do a substitution back and forth.
        var substLocalToBoundVar = new Dictionary<IVariable, Expression>();
        var substBoundVarToLocal = new Dictionary<IVariable, Expression>();
        var boundVars = new List<BoundVar>();
        foreach (var localIdentifierExpr in assignSuchThatStmt.GetAssignedLocals()) {
          var local = localIdentifierExpr.Var;
          var boundVar = new BoundVar(local.Origin, local.Name, local.Type);
          var boundVarIdentifierExpr = new IdentifierExpr(boundVar.Origin, boundVar);
          boundVars.Add(boundVar);
          substLocalToBoundVar.Add(local, boundVarIdentifierExpr);
          substBoundVarToLocal.Add(boundVar, localIdentifierExpr);
        }

        var substituterTo = new Substituter(null, substLocalToBoundVar, new Dictionary<TypeParameter, Type>());
        var existsExpr = new ExistsExpr(assignSuchThatStmt.Origin, boundVars, null,
          substituterTo.Substitute(assignSuchThatStmt.Expr),
          new Attributes("_delayTriggerWarning", new List<Expression>(), substituterTo.SubstAttributes(assignSuchThatStmt.Attributes))) {
          Type = Type.Bool
        };

        ActionsOnSelectedTriggers.Add(() => {
          var substituteFrom = new Substituter(null, substBoundVarToLocal, new Dictionary<TypeParameter, Type>());
          assignSuchThatStmt.TriggerAttributes = substituteFrom.SubstAttributes(existsExpr.Attributes);
        });

        unsplit.Add(existsExpr);
        VisitOneExpr(existsExpr, ref st);
      }

      return true;
    }
  }
}
