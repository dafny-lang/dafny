using System;
using System.Collections.Generic;
using System.Diagnostics.Contracts;
using System.IO;
using System.Linq;
using System.Text.RegularExpressions;
using System.Threading.Tasks;
using Microsoft.Boogie;

namespace Dafny;

// TODO: Refactor so that non-errors (NOT_VERIFIED, DONT_PROCESS_FILES) don't result in non-zero exit codes
public enum ExitValue { SUCCESS = 0, PREPROCESSING_ERROR = 1, DAFNY_ERROR = 2, COMPILE_ERROR = 3, VERIFICATION_ERROR = 4, FORMAT_ERROR = 5 }

/// <summary>
/// Dafny's entry point. A command line that starts with a command runs; one written for the removed legacy CLI, such
/// as <c>dafny /compile:0 Program.dfy</c>, gets the equivalent command printed instead.
/// </summary>
public static class DafnyBackwardsCompatibleCli {

  public static Task<int> Main(string[] args) {
    return MainWithWriters(Console.Out, Console.Error, Console.In, args);
  }

  public static Task<int> MainWithWriters(TextWriter outputWriter, TextWriter errorWriter, TextReader inputReader,
    string[] args) {
    return Task.Run(() => ThreadMain(outputWriter, errorWriter, inputReader, args));
  }

  private static async Task<int> ThreadMain(TextWriter outputWriter, TextWriter errorWriter, TextReader inputReader, string[] args) {
    Contract.Requires(Cce.NonNullElements(args));

    if (args.Length == 0 || IsCommandBasedKeyword(args[0])) {
      return await DafnyNewCli.Execute(inputReader, outputWriter, errorWriter, args);
    }

    var first = args[0];
    if (first.Length > 0 && first[0] != '/' && first[0] != '-' && !File.Exists(first) && first.IndexOf('.') == -1) {
      await outputWriter.WriteLineAsync(
        $"*** Error: '{first}': The first input must be a command or a legacy option or file with supported extension");
      return (int)ExitValue.PREPROCESSING_ERROR;
    }

    return await PrintEquivalent(outputWriter, args);
  }

  private static bool IsCommandBasedKeyword(string first) {
    return DafnyNewCli.RootCommand.Subcommands.Select(c => c.Name).Union(new[]
      { "--version", "-h", DafnyNewCli.ToolchainDebuggingHelpName, "--help", "[parse]", "[suggest]" }).Contains(first);
  }

  /// <summary>
  /// Prints the command lines of the command-based CLI that do what a legacy command line did, and fails. The legacy
  /// requests for the version and for help still answer.
  /// </summary>
  private static async Task<int> PrintEquivalent(TextWriter outputWriter, string[] args) {
    switch (LegacyCommandLineTranslator.Translate(args)) {
      case LegacyCommandLineTranslator.Info info:
        await outputWriter.WriteLineAsync(info.Text);
        return (int)ExitValue.SUCCESS;
      case LegacyCommandLineTranslator.Failure failure:
        await outputWriter.WriteLineAsync(Removed);
        await outputWriter.WriteLineAsync(failure.Message);
        return (int)ExitValue.PREPROCESSING_ERROR;
      case LegacyCommandLineTranslator.Equivalent equivalent:
        await outputWriter.WriteLineAsync(
          $"{Removed} The equivalent command{(equivalent.Commands.Count > 1 ? "s, which run one after the other, are" : " is")}:");
        foreach (var command in equivalent.Commands) {
          await outputWriter.WriteLineAsync("  " + string.Join(" ", command.Prepend("dafny").Select(Quote)));
        }
        foreach (var note in equivalent.Notes) {
          await outputWriter.WriteLineAsync($"Note: {note}");
        }
        await outputWriter.WriteLineAsync("Run 'dafny /help' to see the replacements of all legacy options.");
        return (int)ExitValue.PREPROCESSING_ERROR;
      default:
        throw new InvalidOperationException("unreachable");
    }
  }

  private const string Removed = "*** Error: The legacy command-line interface was removed.";

  /// <summary>
  /// Quotes an argument that has characters the shell would interpret. A POSIX shell gets single quotes; cmd.exe and
  /// PowerShell on Windows get double quotes, with a double quote inside escaped as \", which only cmd.exe reads.
  /// </summary>
  private static string Quote(string argument) {
    if (OperatingSystem.IsWindows()) {
      return Regex.IsMatch(argument, @"^[A-Za-z0-9_./\\:=%+-]+$")
        ? argument
        : "\"" + argument.Replace("\"", "\\\"") + "\"";
    }
    return Regex.IsMatch(argument, @"^[A-Za-z0-9_./:=@%+,-]+$")
      ? argument
      : "'" + argument.Replace("'", @"'\''") + "'";
  }
}
