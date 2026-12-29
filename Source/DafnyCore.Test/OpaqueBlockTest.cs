using Microsoft.Dafny;

namespace DafnyCore.Test;

public class OpaqueBlockTest {
  private static OpaqueBlock Block(List<Statement> body, bool hasBody) =>
    new(SourceOrigin.NoToken, body, [], new Specification<FrameExpression>([], null), [], null, hasBody);

  [Fact]
  public void ABlockWithStatementsHasABody() {
    var assume = new AssumeStmt(SourceOrigin.NoToken, new LiteralExpr(Token.NoToken, true), null);
    Assert.True(Block([assume], hasBody: false).HasBody);
  }

  [Fact]
  public void ClonerKeepsAMissingBody() {
    var clone = (OpaqueBlock)new Cloner().CloneStmt(Block([], hasBody: false), false);
    Assert.False(clone.HasBody);
  }
}
