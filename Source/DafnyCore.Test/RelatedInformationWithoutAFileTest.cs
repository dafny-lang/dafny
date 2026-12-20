using Microsoft.Dafny;

namespace DafnyCore.Test;

public class RelatedInformationWithoutAFileTest {
  private static readonly DafnyRelatedInformation WithoutAFile = new(Token.NoToken.ReportingRange, "", ["without a file"]);

  private static DafnyDiagnostic Diagnostic(TokenRange range, params DafnyRelatedInformation[] relatedInformation) {
    return new DafnyDiagnostic(MessageSource.Verifier, "", range, ["a postcondition could not be proved"], ErrorLevel.Error,
      relatedInformation);
  }

  [Fact]
  public void TheCliWritesItWithoutASnippet() {
    var output = new StringWriter();
    var options = new DafnyOptions(TextReader.Null, output, output);
    options.Set(Snippets.ShowSnippets, true);
    new HumanReadableOutputWriter(options).WriteDiagnostic(Diagnostic(Token.NoToken.ReportingRange, WithoutAFile));
    Assert.Equal("(0,-1): Error: a postcondition could not be proved\n(0,-1): Related location: without a file\n",
      output.ToString());
  }

  [Fact]
  public void TheLanguageServerLeavesItOut() {
    var inAFile = new Token(1, 1) { Uri = new Uri("file:///m.dfy") }.ReportingRange;
    var diagnostic = Diagnostic(inAFile, WithoutAFile, new DafnyRelatedInformation(inAFile, "", ["in a file"]));
    Assert.Equal("in a file", Assert.Single(diagnostic.ToLspDiagnostic().RelatedInformation!).Message);
  }
}
