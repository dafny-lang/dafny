using Microsoft.Dafny;

namespace DafnyCore.Test;

public class LspDiagnosticCodeTest {
  private static DafnyDiagnostic Diagnostic(string? errorId) {
    return new DafnyDiagnostic(MessageSource.Resolver, errorId, new Token(1, 1).ReportingRange, ["a message"],
      ErrorLevel.Error, []);
  }

  [Fact]
  public void IsTheErrorId() {
    var diagnostic = Diagnostic("p_deprecated_semicolon").ToLspDiagnostic();
    Assert.Equal("p_deprecated_semicolon", diagnostic.Code?.String);
    Assert.Equal("https://dafny.org/dafny/HowToFAQ/Errors#p_deprecated_semicolon", diagnostic.CodeDescription?.Href.ToString());
  }

  [Theory]
  [InlineData(null)]
  [InlineData("")]
  [InlineData("none")]
  public void IsAbsentWithoutAnErrorId(string? errorId) {
    var diagnostic = Diagnostic(errorId).ToLspDiagnostic();
    Assert.Null(diagnostic.Code);
    Assert.Null(diagnostic.CodeDescription);
  }
}
