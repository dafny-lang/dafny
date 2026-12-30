using Microsoft.Dafny;

namespace DafnyCore.Test;

public class Z3ExecutablePathTest {
  /// Commands such as build and run have no project unless one is given or found, and report at the command line
  /// also when they have one.
  [Theory]
  [InlineData(false)]
  [InlineData(true)]
  public void AMissingZ3IsReportedAtTheCallersToken(bool withProject) {
    var options = DafnyOptions.Default;
    var noDirectory = Path.Combine(Path.GetTempPath(), Path.GetRandomFileName());
    options.DafnyProject = withProject
      ? new DafnyProject(null, new Uri(Path.Combine(noDirectory, DafnyProject.FileName)), null, new HashSet<string>())
      : null;
    var reporter = new BatchErrorReporter(options);
    var token = new Token(1, 1);

    Assert.Null(options.SetZ3ExecutablePath(reporter, token, noDirectory, noDirectory));

    var error = Assert.Single(reporter.AllMessages);
    Assert.Equal(ErrorLevel.Error, error.Level);
    Assert.StartsWith("Z3 is not found.", error.Message);
    Assert.Same(token, error.Range.StartToken);
  }
}
