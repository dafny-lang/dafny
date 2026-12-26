using System;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.CommandLine;
using System.Linq;
using JetBrains.Annotations;
using Microsoft.Dafny;

namespace Microsoft.Dafny;

public class OptionRegistry {

  /// <summary>
  /// Check that the .doo file format is aware of all options,
  /// and therefore which have to be saved to safely support separate verification/compilation.
  /// </summary>
  public static void CheckOptionsAreKnown(IEnumerable<Option> allOptions) {
    Registrations.Ensure();
    var unsupportedOptions = allOptions.ToHashSet()
      .Where(o =>
        !OptionScopes.ContainsKey(o))
      .ToList();
    if (unsupportedOptions.Any()) {
      throw new Exception($"Internal error - unsupported options registered: {{\n{string.Join(",\n", unsupportedOptions)}\n}}");
    }
  }

  // Partitioning of all options into subsets that must be recorded in a .doo file
  // to guard against unsafe usage.
  // Note that legacy CLI options are not as cleanly enumerated and therefore
  // more difficult to completely categorize, which is the main reason the LibraryBackend
  // is restricted to only the new CLI.
  private static readonly ConcurrentDictionary<Option, GlobalOptionCheck> GlobalOptionChecks = new();
  private static readonly ConcurrentDictionary<Option, OptionScope> OptionScopes = new();

  public static IEnumerable<Option> GlobalOptions {
    get {
      Registrations.Ensure();
      return GlobalOptionChecks.Keys.OrderBy(o => o.NameWithoutDashes());
    }
  }

  public static IEnumerable<Option> TranslationOptions => OptionsIn(OptionScope.Translation);

  public static IEnumerable<Option> ModuleOptions => OptionsIn(OptionScope.Module);

  private static IEnumerable<Option> OptionsIn(OptionScope scope) {
    Registrations.Ensure();
    return OptionScopes.Where(kv => kv.Value == scope).Select(kv => kv.Key).OrderBy(o => o.NameWithoutDashes());
  }

  public static GlobalOptionCheck? GlobalCheck(Option option) {
    Registrations.Ensure();
    return GlobalOptionChecks.GetValueOrDefault(option);
  }

  public static void RegisterOption(Option option, OptionScope scope) {
    if (scope == OptionScope.Global) {
      throw new ArgumentException("Please call RegisterGlobalOption instead");
    }

    AllowRepetition(option);
    OptionScopes[option] = scope;
  }

  // These options' values are never null, as DooFile needs: a list option without values gets an empty list.
  public static void RegisterGlobalOption(Option<bool> option, GlobalOptionCheck check) => RegisterGlobal(option, check);
  public static void RegisterGlobalOption(Option<IEnumerable<string>> option, GlobalOptionCheck check) => RegisterGlobal(option, check);

  private static void RegisterGlobal(Option option, GlobalOptionCheck check) {
    AllowRepetition(option);
    OptionScopes[option] = OptionScope.Global;
    GlobalOptionChecks[option] = check;
  }

  /// <summary>
  /// For an option that takes one value, AllowMultipleArgumentsPerToken only lets it be given more than once.
  /// Registration sets it, so whatever parses options calls Registrations.Ensure first.
  /// </summary>
  private static void AllowRepetition(Option option) {
    if (option.Arity.MaximumNumberOfValues == 1) {
      option.AllowMultipleArgumentsPerToken = true;
    }
  }
}

public enum OptionScope { Cli, Global, Module, Translation }

public delegate bool GlobalOptionCheck(ErrorReporter reporter, IOrigin origin, string prefix, Option option, object localValue, object libraryValue);