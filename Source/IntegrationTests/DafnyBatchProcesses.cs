using System;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Diagnostics;
using System.IO;
using System.Linq;
using System.Runtime.InteropServices;
using System.Text;
using System.Threading;
using System.Threading.Channels;
using System.Threading.Tasks;
using XUnitExtensions.Lit;

[assembly: Xunit.AssemblyFixture(typeof(IntegrationTests.DafnyBatchProcesses))]

namespace IntegrationTests;

/// <summary>
/// A dafny command that runs in one of the long-lived `dafny batch` processes of <see cref="DafnyBatchProcesses"/>
/// rather than in a `dotnet Dafny.dll` process of its own, so that it does not pay for starting dafny. It writes the
/// standard output and standard error and returns the exit code that its own process would. A command that
/// `dafny batch` cannot carry, because it is given standard input or has an argument that is empty or holds a line
/// break, still runs in a process of its own, and so does one that writes a solver log: Boogie gives a log name that
/// its process has used before the suffix ".1", ".2" and so on.
/// </summary>
public class BatchedDafnyCommand : ShellLitCommand {
  private readonly string dafnyDll;
  private readonly string[] dafnyArguments;
  private readonly string[] passthroughEnvironmentVariables;

  public BatchedDafnyCommand(string dafnyDll, IEnumerable<string> arguments,
    IEnumerable<string> passthroughEnvironmentVariables)
    : base("dotnet", new[] { dafnyDll }.Concat(arguments), passthroughEnvironmentVariables) {
    this.dafnyDll = dafnyDll;
    dafnyArguments = Arguments[1..];
    this.passthroughEnvironmentVariables = passthroughEnvironmentVariables.ToArray();
  }

  public override async Task<int> Execute(TextReader inputReader, TextWriter outputWriter, TextWriter errorWriter,
    CancellationToken cancellationToken) {
    // `dafny batch` reads a command from one line, with a NUL character after each field
    if (inputReader != TextReader.Null ||
        dafnyArguments.Any(argument => argument.Length == 0 || argument.IndexOfAny(['\0', '\n', '\r']) >= 0) ||
        dafnyArguments.Any(argument => argument.StartsWith("--solver-log", StringComparison.Ordinal) ||
                                       argument.Contains("proverLog", StringComparison.OrdinalIgnoreCase))) {
      DafnyBatchProcesses.Log($"own-process {string.Join(' ', dafnyArguments)}");
      return await base.Execute(inputReader, outputWriter, errorWriter, cancellationToken);
    }

    // As in ShellLitCommand, which the output of the batch processes is decoded with
    Console.OutputEncoding = Encoding.UTF8;
    var (exitCode, output, error) = await DafnyBatchProcesses.Run(dafnyDll, passthroughEnvironmentVariables,
      Environment.CurrentDirectory, dafnyArguments, cancellationToken);
    await outputWriter.WriteAsync(output);
    outputWriter.Close();
    await errorWriter.WriteAsync(error);
    errorWriter.Close();
    // As ShellLitCommand, once the output of a command that was stopped is written
    cancellationToken.ThrowIfCancellationRequested();
    return exitCode;
  }
}

/// <summary>
/// The `dafny batch` processes that run the commands of the lit tests when DAFNY_INTEGRATION_TESTS_BATCH is true. A
/// process runs one command at a time, so there are about as many as tests that run at the same time. They end when
/// all tests have run, as an assembly fixture.
/// </summary>
public sealed class DafnyBatchProcesses : IAsyncDisposable {
  private static readonly ConcurrentDictionary<string, ConcurrentStack<DafnyBatchProcess>> IdleProcesses = new();
  private static readonly ConcurrentBag<DafnyBatchProcess> AllProcesses = [];

  /// <summary>
  /// Where to log each command and anything the processes write to their own standard output or error, if set
  /// </summary>
  private static readonly string? LogFile = Environment.GetEnvironmentVariable("DAFNY_INTEGRATION_TESTS_BATCH_LOG");
  private static readonly object LogLock = new();

  internal static void Log(string line) {
    if (LogFile == null) {
      return;
    }
    lock (LogLock) {
      File.AppendAllText(LogFile, $"{DateTime.UtcNow:HH:mm:ss.fff} {line}\n");
    }
  }

  internal static async Task<(int ExitCode, string Output, string Error)> Run(string dafnyDll,
    IEnumerable<string> passthroughEnvironmentVariables, string workingDirectory, string[] arguments,
    CancellationToken cancellationToken) {
    var environment = passthroughEnvironmentVariables
      .Select(name => (Name: name, Value: Environment.GetEnvironmentVariable(name))).ToArray();
    // Commands only share processes that they would have started alike
    var key = string.Join('\0', environment.Select(variable => $"{variable.Name}={variable.Value}").Prepend(dafnyDll));
    var idle = IdleProcesses.GetOrAdd(key, _ => new ConcurrentStack<DafnyBatchProcess>());
    DafnyBatchProcess? process;
    // A process can end after its last command, from what that command left running
    while (idle.TryPop(out process) && !process.Alive) {
      await process.DisposeAsync();
    }
    if (process == null) {
      process = DafnyBatchProcess.Start(dafnyDll, environment);
      AllProcesses.Add(process);
    }

    var result = await process.Run(workingDirectory, arguments, cancellationToken);
    if (process.Alive) {
      idle.Push(process);
    } else {
      // The next command gets a new process
      await process.DisposeAsync();
    }
    return result;
  }

  public async ValueTask DisposeAsync() {
    foreach (var process in AllProcesses) {
      await process.DisposeAsync();
    }
  }
}

/// <summary>
/// One `dafny batch` process. It reads the commands from one named pipe and writes their exit codes to another.
/// </summary>
sealed class DafnyBatchProcess : IAsyncDisposable {
  [DllImport("libc", SetLastError = true)]
  private static extern int mkfifo(string path, uint mode);

  private readonly Process process;
  private readonly string directory;
  private readonly FileStream commands;
  private readonly Channel<string> exitCodes = Channel.CreateUnbounded<string>();
  private readonly StringBuilder strayOutput = new();
  private readonly StringBuilder strayError = new();
  private readonly Task strayOutputReader;
  private readonly Task strayErrorReader;
  private int commandCount;
  private bool ended;
  private bool disposed;

  public bool Alive => !ended && !process.HasExited;

  private DafnyBatchProcess(Process process, string directory, FileStream commands, string exitCodesPath) {
    this.process = process;
    this.directory = directory;
    this.commands = commands;
    strayOutputReader = Collect(process.StandardOutput, strayOutput);
    strayErrorReader = Collect(process.StandardError, strayError);
    // A thread of its own reads the exit codes, since a read from a named pipe blocks its thread for the whole command
    new Thread(() => {
      try {
        // Waits for the process to open the pipe, and reads until the process ends
        using var reader = new StreamReader(new FileStream(exitCodesPath, FileMode.Open, FileAccess.Read, FileShare.ReadWrite),
          new UTF8Encoding(false));
        while (reader.ReadLine() is { } line) {
          exitCodes.Writer.TryWrite(line);
        }
      } catch (Exception e) {
        DafnyBatchProcesses.Log($"exit codes of {process.Id}: {e}");
      }
      finally {
        exitCodes.Writer.TryComplete();
      }
    }) { IsBackground = true, Name = $"dafny batch {process.Id} exit codes" }.Start();
  }

  public static DafnyBatchProcess Start(string dafnyDll, (string Name, string? Value)[] environment) {
    var directory = Directory.CreateTempSubdirectory("dafny-batch-").FullName;
    var commandsPath = Path.Combine(directory, "commands");
    var exitCodesPath = Path.Combine(directory, "exit-codes");
    foreach (var pipe in new[] { commandsPath, exitCodesPath }) {
      if (mkfifo(pipe, Convert.ToUInt32("600", 8)) != 0) {
        throw new IOException($"mkfifo {pipe} failed with error {Marshal.GetLastPInvokeError()}");
      }
    }
    // Opening a named pipe for reading and writing does not wait for its other end, so a process that does not start
    // cannot block us here, and writing to it does not fail when the process has ended
    var commands = new FileStream(commandsPath, FileMode.Open, FileAccess.ReadWrite, FileShare.ReadWrite);

    // As ShellLitCommand starts its processes
    var process = new Process();
    process.StartInfo.FileName = "dotnet";
    foreach (var argument in new[] { dafnyDll, "batch", commandsPath, exitCodesPath }) {
      process.StartInfo.ArgumentList.Add(argument);
    }
    process.StartInfo.UseShellExecute = false;
    process.StartInfo.RedirectStandardInput = true;
    process.StartInfo.RedirectStandardOutput = true;
    process.StartInfo.RedirectStandardError = true;
    process.StartInfo.CreateNoWindow = false;
    process.StartInfo.EnvironmentVariables.Clear();
    foreach (var (name, value) in environment) {
      process.StartInfo.EnvironmentVariables.Add(name, value);
    }
    process.StartInfo.EnvironmentVariables["LANG"] = "C.UTF-8";
    process.StartInfo.EnvironmentVariables["PYTHONIOENCODING"] = "UTF-8";
    process.Start();
    // What the commands start reads an empty standard input, as it does in a process of its own
    process.StandardInput.Close();
    DafnyBatchProcesses.Log($"start {process.Id} {directory}");
    return new DafnyBatchProcess(process, directory, commands, exitCodesPath);
  }

  private static async Task Collect(StreamReader reader, StringBuilder text) {
    var buffer = new char[4096];
    int count;
    while ((count = await reader.ReadAsync(buffer)) > 0) {
      lock (text) {
        text.Append(buffer, 0, count);
      }
    }
  }

  private static string TakeStray(StringBuilder text) {
    lock (text) {
      var result = text.ToString();
      text.Clear();
      return result;
    }
  }

  public async Task<(int ExitCode, string Output, string Error)> Run(string workingDirectory, string[] arguments,
    CancellationToken cancellationToken) {
    var number = commandCount++;
    var outputPath = Path.Combine(directory, $"{number}.out");
    var errorPath = Path.Combine(directory, $"{number}.err");
    var before = (Output: TakeStray(strayOutput), Error: TakeStray(strayError));
    if (before.Output.Length + before.Error.Length > 0) {
      DafnyBatchProcesses.Log($"stray-between {process.Id} {number} out={Quote(before.Output)} err={Quote(before.Error)}");
    }

    var command = new StringBuilder();
    foreach (var field in new[] { workingDirectory, outputPath, errorPath }.Concat(arguments)) {
      command.Append(field).Append('\0');
    }
    command.Append('\n');
    var stopwatch = Stopwatch.StartNew();
    commands.Write(Encoding.UTF8.GetBytes(command.ToString()));
    commands.Flush();

    var exitCodeLine = exitCodes.Reader.ReadAsync().AsTask();
    var exited = process.WaitForExitAsync();
    var cancelled = new TaskCompletionSource(TaskCreationOptions.RunContinuationsAsynchronously);
    Task first;
    await using (cancellationToken.Register(() => cancelled.TrySetResult())) {
      first = await Task.WhenAny(exitCodeLine, exited, cancelled.Task);
    }
    var stopped = false;
    if (first == cancelled.Task && !exitCodeLine.IsCompleted) {
      // As ShellLitCommand stops the process of a command, which also ends the solvers and programs it started
      stopped = true;
      try {
        process.Kill(entireProcessTree: true);
      } catch (Exception e) when (e is InvalidOperationException or AggregateException) {
        // It has just ended, or not every process in its tree could be stopped
      }
      await process.WaitForExitAsync();
    } else if (!exitCodeLine.IsCompletedSuccessfully) {
      // The exit code, if the process wrote one before it ended, or the end of the exit codes. Unless it ended before it
      // opened their pipe.
      await Task.WhenAny(exitCodeLine, Task.Delay(TimeSpan.FromSeconds(1)));
    }
    int exitCode;
    string? failure = null;
    if (!stopped && exitCodeLine.IsCompletedSuccessfully) {
      exitCode = int.Parse(exitCodeLine.Result);
    } else if (stopped) {
      // The next command gets a new process
      ended = true;
      exitCode = process.ExitCode;
      // Observes the end of the exit codes
      _ = exitCodeLine.Exception;
    } else {
      // The command fails, as it would if its own process ended that way
      ended = true;
      // The exit codes can end before the process has
      using var grace = new CancellationTokenSource(TimeSpan.FromSeconds(10));
      try {
        await process.WaitForExitAsync(grace.Token);
      } catch (OperationCanceledException) {
        process.Kill(true);
        await process.WaitForExitAsync();
      }
      exitCode = process.ExitCode == 0 ? 1 : process.ExitCode;
      failure = $"The dafny batch process {process.Id} ended during the command, with exit code {process.ExitCode}.";
      // Observes the end of the exit codes
      _ = exitCodeLine.Exception;
    }
    stopwatch.Stop();
    if (!OperatingSystem.IsWindows()) {
      // The exit code of a process on Linux and macOS is a byte
      exitCode &= 0xFF;
    }

    var output = File.Exists(outputPath) ? await File.ReadAllTextAsync(outputPath) : "";
    var error = File.Exists(errorPath) ? await File.ReadAllTextAsync(errorPath) : "";
    File.Delete(outputPath);
    File.Delete(errorPath);
    if (ended) {
      // Until the process's output ends, unless processes it started keep it open
      await Task.WhenAny(Task.WhenAll(strayOutputReader, strayErrorReader), Task.Delay(TimeSpan.FromSeconds(1)));
    }
    var stray = (Output: TakeStray(strayOutput), Error: TakeStray(strayError));
    if (stray.Output.Length + stray.Error.Length > 0) {
      DafnyBatchProcesses.Log($"stray {process.Id} {number} out={Quote(stray.Output)} err={Quote(stray.Error)}");
    }
    DafnyBatchProcesses.Log($"command {process.Id} {number} {stopwatch.ElapsedMilliseconds}ms exit={exitCode}" +
                            $"{(stopped ? " stopped" : ended ? " ended" : "")} {string.Join(' ', arguments)}");
    // Anything the process itself wrote to its standard output or error, such as a process that a command starts
    // without redirecting its output, would have been part of the command's own output
    error += stray.Error + (failure == null ? "" : failure + Environment.NewLine);
    return (exitCode, output + stray.Output, error);
  }

  private static string Quote(string text) {
    return "\"" + text.Replace("\\", "\\\\").Replace("\n", "\\n").Replace("\"", "\\\"") + "\"";
  }

  public async ValueTask DisposeAsync() {
    if (disposed) {
      return;
    }
    disposed = true;
    // At the end of its commands, the process ends by itself
    await commands.DisposeAsync();
    if (!process.WaitForExit(TimeSpan.FromSeconds(60))) {
      process.Kill(true);
    }
    await process.WaitForExitAsync();
    DafnyBatchProcesses.Log($"end {process.Id} exit={process.ExitCode} commands={commandCount}");
    process.Dispose();
    Directory.Delete(directory, true);
  }
}
