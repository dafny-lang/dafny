using System;
using System.CommandLine;
using System.IO;
using System.Threading.Tasks;

namespace Dafny;

/// <summary>
/// Runs dafny commands one after the other in this process, so that they do not each pay for starting dafny.
/// docs/check-examples uses it for the documentation's examples.
/// The commands file holds each command on a line of its own: its working directory, the file for its standard
/// output, the file for its standard error and its arguments, each followed by a NUL character. For each command,
/// its exit code is written to the exit codes file, on a line of its own. Both are usually named pipes.
/// The commands share this process, so what one leaves behind can change the result of a later one; check-examples -p
/// runs each in a process of its own to tell.
/// </summary>
static class BatchCommand {

  private static readonly Argument<FileInfo> CommandsArgument = new("commands");
  private static readonly Argument<FileInfo> ExitCodesArgument = new("exit-codes");

  public static Command Create() {
    var result = new Command("batch", "Run the dafny commands read from a file in this process, one after the other.") {
      Hidden = true
    };
    result.Add(CommandsArgument);
    result.Add(ExitCodesArgument);
    result.SetAction((parseResult, _) =>
      Run(parseResult.GetRequiredValue(CommandsArgument), parseResult.GetRequiredValue(ExitCodesArgument)));
    return result;
  }

  private static async Task<int> Run(FileInfo commandsFile, FileInfo exitCodesFile) {
    using var commands = commandsFile.OpenText();
    await using var exitCodes = exitCodesFile.CreateText();
    var (consoleOutput, consoleError) = (Console.Out, Console.Error);
    while (await commands.ReadLineAsync() is { } line) {
      var command = line.Split('\0')[..^1];
      Environment.CurrentDirectory = command[0];
      int exitCode;
      await using (var outputWriter = new StreamWriter(command[1]))
      await using (var errorWriter = new StreamWriter(command[2])) {
        // As in a process of its own, dafny writes to the console, whose writers are synchronized
        Console.SetOut(outputWriter);
        Console.SetError(errorWriter);
        exitCode = await DafnyBackwardsCompatibleCli.Main(command[3..]);
        Console.SetOut(consoleOutput);
        Console.SetError(consoleError);
      }
      // Only once the command's files are closed, since the exit code tells the reader that they are complete
      await exitCodes.WriteLineAsync(exitCode.ToString());
      await exitCodes.FlushAsync();
    }
    return 0;
  }
}
