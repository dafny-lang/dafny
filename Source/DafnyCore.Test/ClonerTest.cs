using Microsoft.Dafny;
using Microsoft.Extensions.Logging;
using Microsoft.Extensions.Logging.Abstractions;
using OmniSharp.Extensions.LanguageServer.Protocol.Models;
using Tomlyn;

namespace DafnyCore.Test;

public class ClonerTest {
  class DummyDecl : Declaration {
    public DummyDecl(Cloner cloner, Declaration original) : base(cloner, original) {
    }

    public DummyDecl(IOrigin origin, Name name, Attributes attributes) : base(origin, name, attributes) {
    }

    public override SymbolKind? Kind => null;
    public override string GetDescription(DafnyOptions options) {
      return "";
    }
  }

  [Fact]
  public void ClonerKeepsBodyStartTok() {
    var tokenBodyStart = new Token() { line = 2 };
    var rangeToken = new SourceOrigin(Token.NoToken, Token.NoToken);
    var specificationFrame = new LiteralExpr(Microsoft.Dafny.Token.NoToken, 1);
    var formal1 = new Formal(new SourceOrigin(tokenBodyStart, tokenBodyStart), "a", Microsoft.Dafny.Type.Bool, true, false, null);
    var formal2 = new Formal(new SourceOrigin(tokenBodyStart, tokenBodyStart), "b", null, true, false, null);
    var dummyDecl = new Method(rangeToken, new Name(rangeToken, "hello"),
      null, false, false, [], [formal1, formal2],
      [], [],
      new Specification<FrameExpression>(), new Specification<Expression>([], null),
      [], new Specification<FrameExpression>([], null),
      new BlockStmt(rangeToken, []), Token.NoToken);

    dummyDecl.BodyStartTok = tokenBodyStart;
    var cloner = new Cloner();
    var dummyDecl2 = cloner.CloneMethod(dummyDecl);
    Assert.Equal(2, dummyDecl2.BodyStartTok.line);
    Assert.Equal(2, dummyDecl2.Ins[0].StartToken.line);
    Assert.True(dummyDecl2.Ins[0].IsTypeExplicit);
    Assert.Equal(2, dummyDecl2.Ins[1].StartToken.line);
    Assert.False(dummyDecl2.Ins[1].IsTypeExplicit);
  }

  [Fact]
  public void ClonerKeepsElementTypeAliasedToExplicitType() {
    var original = new AllocateArray(Token.NoToken, new UserDefinedType(Token.NoToken, "C", null),
      [new LiteralExpr(Token.NoToken, 10)], null);
    var clone = new AllocateArray(new Cloner(), original);
    Assert.Same(clone.ExplicitType, clone.ElementType);
  }

  [Fact]
  public void ClonerKeepsAnInferredElementType() {
    var original = new AllocateArray(Token.NoToken, null, [new LiteralExpr(Token.NoToken, 10)], null);
    ((InferredTypeProxy)original.ElementType).T = Microsoft.Dafny.Type.Int;
    var clone = new AllocateArray(new Cloner(false, true), original);
    Assert.Same(Microsoft.Dafny.Type.Int, clone.ElementType.Normalize());
  }

  [Fact]
  public void ClonerKeepsFieldTypeAliasedToExplicitType() {
    var original = new Field(Token.NoToken, new Name("f"), false, new UserDefinedType(Token.NoToken, "C", null), null);
    var clone = new Field(new Cloner(), original);
    Assert.Same(clone.ExplicitType, clone.Type);
  }

  [Fact]
  public void ClonerGivesAnIdPatternItsOwnSyntacticType() {
    var original = new IdPattern(Token.NoToken, "e", new UserDefinedType(Token.NoToken, "C", null), null);
    var clone = new IdPattern(new Cloner(), original);
    Assert.NotSame(original.SyntacticType, clone.SyntacticType);
    Assert.Same(clone.SyntacticType, clone.Type);
  }

  [Fact]
  public void ClonerPointsARevealAtTheClonedRequiresLabel() {
    var label = new AssertLabel(Token.NoToken, "P");
    var requires = new AttributedExpression(new LiteralExpr(Token.NoToken, true), label, null);
    var reveal = new HideRevealStmt(Token.NoToken, [], Microsoft.Boogie.HideRevealCmd.Modes.Reveal) { LabeledAsserts = [label] };
    var cloner = new Cloner(false, true);
    var requiresClone = cloner.CloneAttributedExpr(requires);
    var revealClone = new HideRevealStmt(cloner, reveal);
    Assert.NotSame(label, requiresClone.Label);
    Assert.Same(requiresClone.Label, Assert.Single(revealClone.LabeledAsserts));
  }

  [Fact]
  public void ClonerPointsARevealAtTheClonedAssertionOfItsExpression() {
    var label = new AssertLabel(Token.NoToken, "L");
    var assertion = new AssertStmt(Token.NoToken, new LiteralExpr(Token.NoToken, true), label, null);
    var reveal = new HideRevealStmt(Token.NoToken, [], Microsoft.Boogie.HideRevealCmd.Modes.Reveal) { LabeledAsserts = [label] };
    var original = new StmtExpr(Token.NoToken, assertion, new StmtExpr(Token.NoToken, reveal, new LiteralExpr(Token.NoToken, 0)));
    var clone = (StmtExpr)new Cloner(false, true).CloneExpr(original);
    var assertionClone = (AssertStmt)clone.S;
    var revealClone = (HideRevealStmt)((StmtExpr)clone.E).S;
    Assert.NotSame(label, assertionClone.Label);
    Assert.Same(assertionClone.Label, Assert.Single(revealClone.LabeledAsserts));
  }
}