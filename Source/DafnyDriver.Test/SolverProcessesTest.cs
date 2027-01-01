using System.Diagnostics;
using Dafny;

namespace DafnyDriver.Test;

public class SolverProcessesTest {

  [Theory]
  [InlineData("verify")]
  [InlineData("measure-complexity")]
  public async Task EndWithTheCommand(string command) {
    var directory = Directory.CreateTempSubdirectory().FullName;
    try {
      // A copy of the solver with a name of its own, so that only the processes this command starts count
      var name = "z3-" + Path.GetRandomFileName()[..8];
      var extension = OperatingSystem.IsWindows() ? ".exe" : "";
      var solver = Path.Combine(directory, name + extension);
      File.Copy(Path.Combine(AppContext.BaseDirectory, "z3", "bin", $"z3-{DafnyOptions.DefaultZ3Version}{extension}"), solver);
      var program = Path.Combine(directory, "program.dfy");
      await File.WriteAllTextAsync(program, "method M(x: int) returns (y: int) ensures y > x { y := x + 1; }");

      var output = new StringWriter();
      var exitCode = await DafnyBackwardsCompatibleCli.MainWithWriters(output, output, TextReader.Null,
        [command, "--solver-path", solver, program]);
      Assert.True(exitCode == 0, output.ToString());

      // The solver processes end asynchronously, soon after the command
      for (var waited = 0; Process.GetProcessesByName(name).Length > 0; waited++) {
        Assert.True(waited < 50, "The solver processes outlived the command");
        await Task.Delay(100);
      }
    }
    finally {
      try {
        Directory.Delete(directory, true);
      } catch (Exception e) when (e is IOException or UnauthorizedAccessException) {
        // On Windows, a copy that a solver process still runs can't be deleted
      }
    }
  }
}
