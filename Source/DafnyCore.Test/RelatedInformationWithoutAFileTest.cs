using Microsoft.Dafny;

namespace DafnyCore.Test;

/// Related information whose range has no file, as one of Token.NoToken has.
public class RelatedInformationWithoutAFileTest {
  private static readonly Token InAFile = new(7, 12) { Uri = new Uri("file:///nowhere/m.dfy"), val = "in" };

  private static DafnyDiagnostic Diagnostic(TokenRange range) {
    return new DafnyDiagnostic(MessageSource.Verifier, "", range, ["a postcondition could not be proved"], ErrorLevel.Error, [
      new DafnyRelatedInformation(Token.NoToken.ReportingRange, "", ["without a file"]),
      new DafnyRelatedInformation(InAFile.ReportingRange, "", ["in a file"])
    ]);
  }

  [Fact]
  public void TheCliWritesItWithoutASnippet() {
    var output = new StringWriter();
    var options = DafnyOptions.CreateUsingOldParser(output);
    options.Set(Snippets.ShowSnippets, true);
    new HumanReadableOutputWriter(options).WriteDiagnostic(Diagnostic(Token.NoToken.ReportingRange));
    Assert.Contains("(0,-1): Related location: without a file\n", output.ToString());
  }

  [Fact]
  public void TheLanguageServerLeavesItOut() {
    var relatedInformation = Diagnostic(InAFile.ReportingRange).ToLspDiagnostic().RelatedInformation!;
    Assert.Equal("in a file", Assert.Single(relatedInformation).Message);
  }
}
