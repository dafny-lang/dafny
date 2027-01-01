using System.Diagnostics;
using System.Reflection;

namespace DafnyDriver.Test;

public class BatchCommandTest {

  [Fact]
  public async Task RunsEachCommandInItsDirectoryWithItsOwnOutputAndExitCode() {
    var directory = Directory.CreateTempSubdirectory().FullName;
    // Each command names its program relative to a working directory of its own
    var correct = Directory.CreateDirectory(Path.Combine(directory, "correct")).FullName;
    var wrong = Directory.CreateDirectory(Path.Combine(directory, "wrong")).FullName;
    await File.WriteAllTextAsync(Path.Combine(correct, "program.dfy"), "method M() ensures true {}");
    await File.WriteAllTextAsync(Path.Combine(wrong, "program.dfy"), "method M() { var x: int := true; }");
    string Output(int i) => Path.Combine(directory, $"{i}.out");
    string Error(int i) => Path.Combine(directory, $"{i}.err");
    string Command(int i, string workingDirectory, params string[] arguments) =>
      string.Concat(new[] { workingDirectory, Output(i), Error(i) }.Concat(arguments).Select(field => field + '\0')) + '\n';
    var commands = Path.Combine(directory, "commands");
    var exitCodes = Path.Combine(directory, "exit-codes");
    await File.WriteAllTextAsync(commands,
      Command(0, correct, "resolve", "program.dfy") + Command(1, wrong, "resolve", "program.dfy"));

    // In a process of its own, since the commands change the working directory and the console of their process
    var dafny = Path.Join(Path.GetDirectoryName(Assembly.GetExecutingAssembly().Location), "DafnyDriver.dll");
    using var process = Process.Start(new ProcessStartInfo("dotnet") { ArgumentList = { dafny, "batch", commands, exitCodes } })!;
    await process.WaitForExitAsync();

    Assert.Equal(new[] { "0", "2" }, await File.ReadAllLinesAsync(exitCodes));
    Assert.Contains("Dafny program verifier did not attempt verification", await File.ReadAllTextAsync(Output(0)));
    Assert.Contains("Error: boolean literal used as if it had type int", await File.ReadAllTextAsync(Output(1)));
    Directory.Delete(directory, true);
  }
}
