using Microsoft.Dafny;

namespace DafnyCore.Test;

public class DafnyProjectTest {
  [Fact]
  public void Equality() {
    var randomFileName = Path.GetTempFileName();
    var first = new DafnyProject(null, new Uri(randomFileName, UriKind.Absolute), null,
      new[] { "a", "a2" }.ToHashSet(),
      new[] { "b", "b2" }.ToHashSet(), new Dictionary<string, object>() {
        { "c", "d" },
        { "e", "f" }
      }
    );

    var second = new DafnyProject(null, new Uri(randomFileName, UriKind.Absolute), null,
      new[] { "a2", "a" }.ToHashSet(),
      new[] { "b2", "b" }.ToHashSet(),
      new Dictionary<string, object>() {
        { "e", "f" },
        { "c", "d" },
      }
    );

    Assert.Equal(first, second);

    first.Options.Add("k", "1, 2, 3");
    second.Options.Add("k", "1, 2, 3");

    Assert.Equal(first, second);

    first.Options.Add("m", "1, 2, 3");
    second.Options.Add("m", "3, 2, 1");
    Assert.NotEqual(first, second);
  }

  [Theory]
  // A value of the wrong kind, under a quoted key: `base` names one file.
  [InlineData("\"base\" = [\"common.dfyconfig.toml\"]", 1, 10)]
  // A table that is defined twice, which TomlSerializer by itself merges.
  [InlineData("[options]\na = 1\n[options]\nb = 2", 3, 1)]
  // An unknown table.
  [InlineData("includes = [\"a.dfy\"]\n[option]\nwarn-shadowing = true", 2, 2)]
  // A table for a string, which TomlSerializer by itself reports without a position.
  [InlineData("includes = [\"a.dfy\"]\n[base]\nx = 1", 2, 2)]
  // The same through a dotted key.
  [InlineData("includes = [\"a.dfy\"]\nbase.file = \"x\"", 2, 1)]
  // An array of tables, which no property holds.
  [InlineData("includes = [\"a.dfy\"]\n[[options]]\nx = 1", 2, 3)]
  public async Task MalformedProjectFileGivesAnErrorAtItsPosition(string text, int line, int column) {
    var error = Assert.Single(await ProjectFileErrors(text));
    Assert.Equal((line, column), (error.Range.StartToken.line, error.Range.StartToken.col));
  }

  [Fact]
  public async Task ProjectFileGivesAnErrorForEachUnknownKey() {
    var errors = await ProjectFileErrors("includess = [\"a.dfy\"]\nexcludess = [\"b.dfy\"]");
    Assert.Equal(new[] { (1, 1), (2, 1) }, errors.Select(error => (error.Range.StartToken.line, error.Range.StartToken.col)));
  }

  [Fact]
  public async Task ProjectFileGivesItsErrorsInOrder() {
    // Tomlyn reports the missing `]` before the string that the newline cuts short.
    var errors = (await ProjectFileErrors("includes = [\"a.dfy]\n")).Select(error => (error.Range.StartToken.line, error.Range.StartToken.col)).ToList();
    Assert.True(errors.Count > 1);
    Assert.Equal(errors.Order(), errors);
  }

  private static async Task<IEnumerable<DafnyDiagnostic>> ProjectFileErrors(string text) {
    var uri = new Uri(Path.Combine(Path.GetTempPath(), DafnyProject.FileName));
    var project = await DafnyProject.Open(new InMemoryFileSystem(new Dictionary<Uri, string> { [uri] = text }), uri, Token.Cli);
    return project.Errors.AllMessagesByLevel[ErrorLevel.Error];
  }

  // Regression test for https://github.com/dafny-lang/dafny/issues/6476: an include like `file.dfy` must not
  // also match `File.dfy`. The strict check only applies where it's both relevant and constructible -- a
  // case-sensitive OS whose filesystem actually distinguishes the two files (e.g. a typical Linux runner).
  [Fact]
  public void IncludeMatchingDoesNotMatchOtherCasingsOnCaseSensitiveOs() {
    var directory = Path.Combine(Path.GetTempPath(), "dafny-6476-" + Guid.NewGuid().ToString("N"));
    Directory.CreateDirectory(directory);
    try {
      File.WriteAllText(Path.Combine(directory, "file.dfy"), "");
      // On a case-insensitive filesystem this overwrites file.dfy (one file remains); on a case-sensitive
      // one it creates a distinct second file.
      File.WriteAllText(Path.Combine(directory, "File.dfy"), "");
      var distinctFilesExist = Directory.GetFiles(directory, "*.dfy").Length == 2;

      var projectUri = new Uri(Path.Combine(directory, DafnyProject.FileName));
      var project = new DafnyProject(null, projectUri, null, new HashSet<string> { "file.dfy" });

      var matched = project.GetRootSourceUris(OnDiskFileSystem.Instance)
        .Select(uri => Path.GetFileName(uri.LocalPath)).ToHashSet();

      var caseSensitiveOs = DafnyProject.FileSystemCaseComparison == StringComparison.Ordinal;
      if (caseSensitiveOs && distinctFilesExist) {
        // The include `file.dfy` selects only `file.dfy`, never the unrelated `File.dfy`.
        Assert.Contains("file.dfy", matched);
        Assert.DoesNotContain("File.dfy", matched);
      } else {
        // Case-insensitive OS/filesystem: the include still resolves the (single) file.
        Assert.NotEmpty(matched);
      }
    }
    finally {
      Directory.Delete(directory, true);
    }
  }
}
