using System.Text.RegularExpressions;
using Microsoft.Dafny;
using Microsoft.Dafny.Compilers;

namespace DafnyDriver.Test;

public class CoverageReportTest {
  /// Through the hook, the program prints the name of the file Dafny gave it for its tallies, then fails after writing
  /// them, writes a tally above int.MaxValue itself, or loses the name as if run by itself. Dafny must still read the
  /// tallies, report the program's outcome and delete the file.
  [Theory]
  [InlineData("System.Environment.ExitCode = 1;", 3)]
  [InlineData("System.IO.File.WriteAllText(file, \"2147483648\"); System.Environment.Exit(0);", 0)]
  [InlineData("System.Environment.SetEnvironmentVariable(variable, null);", 0)]
  public async Task LeavesNoTalliesFileBehind(string hook, int expectedExitCode) {
    var directory = Directory.CreateTempSubdirectory().FullName;
    try {
      var program = Path.Combine(directory, "Program.dfy");
      await File.WriteAllTextAsync(program, "method {:extern \"Hook\", \"Run\"} Hook() method Main() { Hook(); }");
      var hookFile = Path.Combine(directory, "Hook.cs");
      await File.WriteAllTextAsync(hookFile, $$"""
        public static class Hook {
          public static void Run() {
            var variable = "{{CoverageInstrumenter.TalliesFileVariable}}";
            var file = System.Environment.GetEnvironmentVariable(variable);
            System.Console.WriteLine("tallies: " + file);
            {{hook}}
          }
        }
        """);

      var output = new StringWriter();
      var exitCode = await DafnyBackwardsCompatibleCli.MainWithWriters(output, output, TextReader.Null,
        ["run", "--target:cs", "--coverage-report", Path.Combine(directory, "report"), "--input", hookFile, program]);
      Assert.True(exitCode == expectedExitCode, output.ToString());

      var talliesFile = Regex.Match(output.ToString(), "tallies: (.+)").Groups[1].Value.Trim();
      Assert.NotEmpty(talliesFile);
      Assert.False(File.Exists(talliesFile));
    }
    finally {
      try {
        Directory.Delete(directory, true);
      } catch (IOException) {
        // On Windows, a virus scanner may still have the program open.
      }
    }
  }
}
