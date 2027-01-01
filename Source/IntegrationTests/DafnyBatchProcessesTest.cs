using System;
using System.IO;
using System.Linq;
using System.Threading;
using System.Threading.Tasks;
using Dafny;
using Xunit;
using XUnitExtensions.Lit;

namespace IntegrationTests;

public class DafnyBatchProcessesTest : IDisposable {
  private static readonly string DafnyDll = typeof(Dafny.Dafny).Assembly.Location;
  private readonly string directory = Directory.CreateTempSubdirectory().FullName;

  public void Dispose() {
    Directory.Delete(directory, true);
  }

  private string Program(string name, string text) {
    var path = Path.Combine(directory, name);
    File.WriteAllText(path, text);
    return path;
  }

  private static async Task<(int ExitCode, string Output, string Error)> Run(ILitCommand command, string? input = null,
    CancellationToken cancellationToken = default) {
    var output = new StringWriter();
    var error = new StringWriter();
    var exitCode = await command.Execute(input == null ? TextReader.Null : new StringReader(input), output, error,
      cancellationToken);
    return (exitCode, output.ToString(), error.ToString());
  }

  private static ShellLitCommand OwnProcess(params string[] arguments) =>
    new("dotnet", arguments.Prepend(DafnyDll), DafnyCliTests.ReferencedEnvironmentVariables);

  private static BatchedDafnyCommand Batched(params string[] arguments) =>
    new(DafnyDll, arguments, DafnyCliTests.ReferencedEnvironmentVariables);

  [Fact]
  public async Task WritesAndReturnsWhatItsOwnProcessWould() {
    var correct = Program("correct.dfy", "method M() ensures true {}");
    var wrong = Program("wrong.dfy", "method M() { var x: int := true; }");
    string[][] commands = [
      ["resolve", "--use-basename-for-filename", correct],
      ["resolve", "--use-basename-for-filename", wrong],
      // Arguments that a batch cannot carry
      ["resolve", "--use-basename-for-filename", "", correct],
      ["resolve", "--use-basename-for-filename", "two\nlines.dfy"]
    ];
    foreach (var arguments in commands) {
      Assert.Equal(await Run(OwnProcess(arguments)), await Run(Batched(arguments)));
    }
    Assert.Equal(await Run(OwnProcess("resolve", "--stdin"), "method M() {}"),
      await Run(Batched("resolve", "--stdin"), "method M() {}"));
  }

  [Fact]
  public async Task WritesASolverLogUnderTheNameItIsGiven() {
    // The uniformity check runs these tests without a solver
    var solver = Path.Join(Path.GetDirectoryName(DafnyDll), "z3", "bin", $"z3-{DafnyOptions.DefaultZ3Version}");
    Assert.SkipUnless(File.Exists(solver), $"No solver at {solver}");
    var program = Program("program.dfy", "method M() ensures 1 + 1 == 2 {}");
    var log = Path.Combine(directory, "log.smt2");
    // In one process, Boogie would write the second log to log.smt2.1
    for (var i = 0; i < 2; i++) {
      Assert.Equal(0, (await Run(Batched("verify", "--cores=1", $"--solver-log={log}", program))).ExitCode);
    }
    Assert.True(File.Exists(log));
    Assert.False(File.Exists(log + ".1"));
  }

  [Fact]
  public async Task FailsACommandWhoseProcessEndsAndReplacesTheProcess() {
    var program = Program("program.dfy", "method M() {}");
    // Without a Rust target, --raw-pointers makes dafny end its process
    var (exitCode, _, error) = await Run(Batched("resolve", "--raw-pointers", program));
    Assert.Equal(1, exitCode);
    Assert.Contains("ended during the command", error);
    Assert.Equal(0, (await Run(Batched("resolve", program))).ExitCode);
  }

  [Fact]
  public async Task StopsACommandThatIsCancelledAndReplacesTheProcess() {
    var program = Program("program.dfy", "method M() {}");
    using var cancellation = new CancellationTokenSource(TimeSpan.FromSeconds(3));
    // Waits for a debugger to attach, until its process is killed
    await Assert.ThrowsAnyAsync<OperationCanceledException>(() =>
      Run(Batched("resolve", "--wait-for-debugger", program), cancellationToken: cancellation.Token));
    Assert.Equal(0, (await Run(Batched("resolve", program))).ExitCode);
  }
}
