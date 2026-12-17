#nullable disable
using System.Collections.Generic;
using System.CommandLine;
using System.Reflection;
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
    // Registering lets the option be repeated.
    Registrations.Ensure();
    return RootCommands.GetValue(option, o => new RootCommand { o }).Parse(tokens);
  }

  private static readonly MethodInfo GenericGetValue = typeof(ParseResult).GetMethod(nameof(ParseResult.GetValue), 1,
    [typeof(Option<>).MakeGenericType(System.Type.MakeGenericMethodParameter(0))])!;

  /// <summary>
  /// The value of an option whose type is only known at run time, converted to that type.
  /// </summary>
  public static object GetValue(this ParseResult result, Option option) {
    return GenericGetValue.MakeGenericMethod(option.ValueType)
      .Invoke(result, BindingFlags.DoNotWrapExceptions, null, [option], null);
  }
}
