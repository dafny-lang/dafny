using System.Diagnostics;
using System.Text;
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

      var output = new SolverWatchingWriter(name);
      var writer = TextWriter.Synchronized(output);
      var exitCode = await DafnyBackwardsCompatibleCli.MainWithWriters(writer, writer, TextReader.Null,
        [command, "--solver-path", solver, program]);
      Assert.True(exitCode == 0, output.ToString());
      Assert.True(output.SawSolver, $"No process of the copy ran while the command reported its result:\n{output}");

      // The solver processes end soon after the command. Wait without blocking: this may run on the thread that has yet
      // to hand back the last solver.
      foreach (var process in Process.GetProcessesByName(name)) {
        try {
          await process.WaitForExitAsync().WaitAsync(TimeSpan.FromSeconds(5));
        } catch (TimeoutException) {
          Assert.Fail($"Solver process {process.Id}, started at {process.StartTime:O}, outlived the command");
        }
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

  /// Records whether a process of the solver copy runs when the command ends a line of its output, as when it
  /// reports its result, which is before it ends its solver processes.
  private class SolverWatchingWriter(string name) : TextWriter {
    private readonly StringBuilder text = new();
    public bool SawSolver { get; private set; }
    public override Encoding Encoding => Encoding.UTF8;

    public override void Write(char value) {
      if (value == '\n') {
        SawSolver |= Process.GetProcessesByName(name).Length > 0;
      }
      text.Append(value);
    }

    public override string ToString() => text.ToString();
  }
}
