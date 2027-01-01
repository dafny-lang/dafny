using System;
using System.Diagnostics;
using System.IO;
using System.Threading;
using System.Threading.Tasks;
using Xunit;
using XUnitExtensions.Lit;

namespace IntegrationTests;

public class LitTestCaseTest(ITestOutputHelper output) {
  // Returns normally once cancelled, so that only LitTestCase can keep the next command from starting
  private class RecordingCommand(string name) : ILitCommand {
    public bool Started { get; private set; }
    public bool Cancelled { get; private set; }

    public async Task<int> Execute(TextReader inputReader, TextWriter outputWriter, TextWriter errorWriter,
      CancellationToken cancellationToken) {
      Started = true;
      await outputWriter.WriteAsync($"{name} started");
      try {
        await Task.Delay(Timeout.Infinite, cancellationToken);
      } catch (OperationCanceledException) {
        Cancelled = true;
      }
      return 0;
    }

    public override string ToString() => name;
  }

  [Fact]
  public void TestCaseThatDoesNotFinishInTimeFailsAndStops() {
    var directory = Directory.CreateTempSubdirectory();
    var first = new RecordingCommand("first");
    var second = new RecordingCommand("second");
    var testCase = new LitTestCase(Path.Join(directory.FullName, "test.dfy"), [first, second], false);
    var exception = Assert.Throws<TimeoutException>(() => testCase.Run(output, TimeSpan.FromSeconds(5), TimeSpan.FromSeconds(10)));
    Assert.EndsWith(", while running: first\nOutput:\nfirst started\nError:\n", exception.Message);
    Assert.True(first.Cancelled);
    Assert.False(second.Started);
    directory.Delete(true);
  }

  [Fact]
  public async Task CommandsThatRunAnotherPassOnTheirCancellation() {
    // The OrCommand's left side fails, so that its right side runs too
    Func<ILitCommand, ILitCommand>[] wrappers = [
      c => new NotCommand(c), c => new ExitCommand("-any", c), c => new OrCommand(new NotCommand(c), c),
      c => new StdInCommand("", c), c => new LitCommandWithRedirection(c, null, null, false, null),
      c => new DelayedLitCommand(() => c)
    ];
    foreach (var wrap in wrappers) {
      var inner = new RecordingCommand("inner");
      var command = wrap(inner);
      var execution = command.Execute(TextReader.Null, new StringWriter(), new StringWriter(), new CancellationToken(true));
      await Task.WhenAny(execution, Task.Delay(TimeSpan.FromSeconds(10), TestContext.Current.CancellationToken));
      Assert.True(execution.IsCompletedSuccessfully && inner.Cancelled, command.GetType().Name);
    }
  }

  // Ignores its cancellation, like a command that runs in the test process
  private class StuckCommand : ILitCommand {
    public async Task<int> Execute(TextReader inputReader, TextWriter outputWriter, TextWriter errorWriter,
      CancellationToken cancellationToken) {
      await Task.Delay(TimeSpan.FromSeconds(30));
      return 0;
    }

    public override string ToString() => "stuck";
  }

  [Fact]
  public void TestCaseWhoseCommandDoesNotStopFailsAfterItsStopTimeout() {
    var directory = Directory.CreateTempSubdirectory();
    var testCase = new LitTestCase(Path.Join(directory.FullName, "test.dfy"), [new StuckCommand()], false);
    var exception = Assert.Throws<TimeoutException>(() =>
      testCase.Run(output, TimeSpan.FromSeconds(5), TimeSpan.FromSeconds(1)));
    Assert.EndsWith(", while running: stuck, which did not stop within 00:00:01", exception.Message);
    directory.Delete(true);
  }

  [Fact]
  public async Task CancellingAShellCommandStopsItsProcessAndTheOnesItStarted() {
    Assert.SkipWhen(OperatingSystem.IsWindows(), "Uses sh");
    // The "; true" makes sh run sleep as a child, which keeps the output pipe open if only sh is stopped
    var command = new ShellLitCommand("sh", ["-c", "echo started; sleep 60; true"], ["PATH"]);
    var outputWriter = new StringWriter();
    using var cancellation = new CancellationTokenSource(TimeSpan.FromSeconds(5));
    var stopwatch = Stopwatch.StartNew();
    await Assert.ThrowsAnyAsync<OperationCanceledException>(() =>
      command.Execute(TextReader.Null, outputWriter, new StringWriter(), cancellation.Token));
    Assert.True(stopwatch.Elapsed < TimeSpan.FromSeconds(30), $"The command took {stopwatch.Elapsed}");
    Assert.Equal("started\n", outputWriter.ToString());
  }

  [Fact]
  public async Task AShellCommandCanReadAndWriteMoreThanAPipeHolds() {
    Assert.SkipWhen(OperatingSystem.IsWindows(), "Uses tee");
    var input = new string('a', 4_000_000);
    var command = new ShellLitCommand("tee", ["/dev/stderr"], ["PATH"]);
    var outputWriter = new StringWriter();
    var errorWriter = new StringWriter();
    // Stops the command if it hangs
    using var cancellation = new CancellationTokenSource(TimeSpan.FromSeconds(60));
    Assert.Equal(0, await command.Execute(new StringReader(input), outputWriter, errorWriter, cancellation.Token));
    Assert.Equal(input, outputWriter.ToString());
    Assert.Equal(input, errorWriter.ToString());
  }
}
