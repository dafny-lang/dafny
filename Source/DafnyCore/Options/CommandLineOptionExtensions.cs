using System.Collections.Generic;
using System.CommandLine;
using System.Runtime.CompilerServices;

namespace Microsoft.Dafny;

public static class CommandLineOptionExtensions {
  /// <summary>
  /// The option's name without its leading dashes, as dfyconfig.toml, .doo files, translation records and Dafny's
  /// messages spell it. System.CommandLine's <see cref="Symbol.Name"/> keeps the dashes.
  /// </summary>
  public static string NameWithoutDashes(this Option option) {
    return option.Name.TrimStart('-');
  }

  // Adding an option to a command makes the command its parent for good, so each option gets one root command.
  private static readonly ConditionalWeakTable<Option, RootCommand> RootCommands = new();

  /// <summary>
  /// Parses command line tokens, such as <c>--name value</c>, that mention only this option.
  /// </summary>
  public static ParseResult ParseAlone(this Option option, IReadOnlyList<string> tokens) {
    return RootCommands.GetValue(option, o => new RootCommand { o }).Parse(tokens);
  }
}
