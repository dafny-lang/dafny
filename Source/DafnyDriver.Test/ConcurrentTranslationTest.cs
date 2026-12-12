using System.Text;
using Microsoft.Dafny;

namespace DafnyDriver.Test;

public class ConcurrentTranslationTest {
  /// Translations that run at once in one process must each give the output of a translation alone. The program
  /// is set comprehensions, because compiling one substitutes into it.
  [Fact]
  public async Task ConcurrentTranslationsOfSetComprehensionsAgree() {
    var directory = Directory.CreateTempSubdirectory("dafny-concurrent-translation").FullName;
    try {
      var source = Path.Combine(directory, "comprehensions.dfy");
      var program = new StringBuilder("method Main() {\n");
      for (var i = 0; i < 300; i++) {
        program.AppendLine($"  var s{i} := set x: int | 0 <= x < {i + 2} :: x + {i};");
        program.AppendLine($"  print |s{i}|, \"\\n\";");
      }
      program.AppendLine("}");
      await File.WriteAllTextAsync(source, program.ToString());

      var expected = await Translate(source, Path.Combine(directory, "sequential"));
      for (var round = 0; round < 5; round++) {
        var outputs = await Task.WhenAll(Enumerable.Range(0, 8).Select(i =>
          Task.Run(() => Translate(source, Path.Combine(directory, $"round{round}-{i}")))));
        Assert.All(outputs, output => Assert.Equal(expected, output));
      }
    }
    finally {
      Directory.Delete(directory, true);
    }
  }

  private static async Task<string> Translate(string source, string outputDirectory) {
    var output = new StringWriter();
    var exitCode = await DafnyBackwardsCompatibleCli.MainWithWriters(output, output, TextReader.Null,
      ["translate", "cs", "--no-verify", "--allow-warnings", source, "--output", Path.Combine(outputDirectory, "comprehensions")]);
    Assert.True(exitCode == 0, output.ToString());
    var translation = await File.ReadAllTextAsync(Path.Combine(outputDirectory, "comprehensions.cs"));
    return translation.Replace(outputDirectory, "OUTPUT");
  }
}
