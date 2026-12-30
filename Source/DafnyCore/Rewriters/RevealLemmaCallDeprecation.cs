using System;
using System.Collections.Generic;
using System.Linq;
using static Microsoft.Dafny.RewriterErrors;

namespace Microsoft.Dafny;

/// <summary>
/// Reports a call of the lemma reveal_F that Dafny generates for an opaque function or constant F as deprecated, in
/// favor of the reveal statement "reveal F;".
/// </summary>
public class RevealLemmaCallDeprecation : IRewriter {
  public RevealLemmaCallDeprecation(ErrorReporter reporter) : base(reporter) {
  }

  internal override void PostResolve(ModuleDefinition moduleDefinition) {
    new CallChecker(Reporter).VisitDeclarations(moduleDefinition.TopLevelDecls.ToList());
  }

  private class CallChecker(ErrorReporter reporter) : ASTVisitor<IASTVisitorContext> {
    // prefix lemmas and predicates repeat the calls of their extreme lemmas and predicates, and a flattened match repeats
    // the calls of a case in each branch that the case covers
    private readonly HashSet<(Uri, int)> reported = [];

    public override IASTVisitorContext GetContext(IASTVisitorContext astVisitorContext, bool inFunctionPostcondition) {
      return astVisitorContext;
    }

    protected override bool VisitOneStatement(Statement stmt, IASTVisitorContext context) {
      if (stmt is HideRevealStmt) {
        // the calls that a hide or reveal statement stands for are not written in the program
        return false;
      }
      // a refining module's copy of a call is reported where the call is written
      if (stmt is CallStmt { MethodSelect.Member: MethodOrConstructor lemma } call &&
          Attributes.Contains(lemma.Attributes, "opaque_reveal") && !call.Origin.IsCopy &&
          reported.Add((call.Origin.Uri, call.Origin.pos))) {
        var written = call.MethodSelect.Origin.EntireRangeWithFallback.PrintOriginal();
        var qualifier = written.EndsWith(lemma.Name) ? written[..^lemma.Name.Length] : "";
        var revealed = lemma.Name[HideRevealStmt.RevealLemmaPrefix.Length..];
        reporter.Deprecated(MessageSource.Rewriter, ErrorId.rw_reveal_lemma_call_deprecated, call.Origin,
          $"calling '{lemma.Name}' is deprecated; use the reveal statement 'reveal {qualifier}{revealed};' instead");
      }
      return true;
    }
  }
}
