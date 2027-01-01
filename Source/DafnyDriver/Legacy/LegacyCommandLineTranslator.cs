#nullable enable
using System;
using System.Collections;
using System.Collections.Generic;
using System.CommandLine;
using System.Globalization;
using System.IO;
using System.Linq;
using System.Text;
using DafnyCore;
using Dafny.Compilers;
using Bpl = Microsoft.Boogie;

namespace Dafny;

/// <summary>
/// Translates a command line written for the removed legacy CLI (no command, Boogie-style options such as /compile:0)
/// into the command lines of the command-based CLI that do what it did, including its defaults, so that Dafny can
/// print them. The translation does not use the legacy option parser. Options of the command-based CLI (--name) may
/// be mixed in.
/// </summary>
internal static class LegacyCommandLineTranslator {

  public abstract record Result;

  /// <summary>
  /// The command lines that do what the legacy command line did, in order, and notes on what has no equivalent. A
  /// second command line only occurs for the legacy modes that compile or run whether or not verification succeeds:
  /// the first one verifies, the second one skips verification.
  /// </summary>
  public sealed record Equivalent(IReadOnlyList<IReadOnlyList<string>> Commands, IReadOnlyList<string> Notes) : Result;

  /// <summary>Print the text and exit successfully, as for /version.</summary>
  public sealed record Info(string Text) : Result;

  /// <summary>Print the message and exit with a command-line error.</summary>
  public sealed record Failure(string Message) : Result;

  private sealed record LegacyOption(string Name, string? Value, string Raw);

  private sealed class State {
    /// <summary>The value of /compile, if given; the legacy default is 1.</summary>
    public int? Compile;
    public bool NoVerify;
    public bool DafnyVerify = true;
    public int Spill;
    public bool RunAllTests;
    public string? RunAllTestsRaw;
    public string? CompileTarget;
    public string? MixedInTarget;
    public string? Target => MixedInTarget ?? CompileTarget;
    public string? Output;
    public bool Verbose = true;
    public bool AllowAxioms = true;
    public bool WarningsAsErrors;
    public int DefiniteAssignment = 1;
    public bool UseRuntimeLib;
    public string? PrintIncludesRaw;
    public string? InfoRequest;
    public readonly List<string> Files = new();
    public readonly List<string> ProgramArguments = new();
    public readonly List<(Option Option, string? Value, string Raw)> Options = new();
    public readonly List<string> BoogieArguments = new();
    public readonly List<(string Name, string? Value, string Raw)> NewOptions = new();
    public readonly HashSet<string> UsedNewOptions = new();
    public readonly List<string> Notes = new();
    public readonly List<string> Errors = new();

    public void Add(Option option, string? value, LegacyOption legacy) {
      Options.Add((option, value, legacy.Raw));
    }

    /// <summary>The last value of a flag of the command-based CLI that the command line mixes in, if any.</summary>
    public bool? MixedIn(Option<bool> option) {
      var last = NewOptions.LastOrDefault(o => o.Name == option.Name || option.Aliases.Contains(o.Name));
      return last.Name == null ? null : !string.Equals(last.Value, "false", StringComparison.OrdinalIgnoreCase);
    }
  }

  /// <summary>
  /// A translated command line, the legacy options and files that it renders, and those that it leaves out, with the
  /// note for each.
  /// </summary>
  private sealed record Line(List<string> Arguments, HashSet<string> Rendered, List<(string Key, string Note)> LeftOut);

  private delegate void Handler(State state, LegacyOption option);

  /// <summary>
  /// How to translate a legacy option: <paramref name="Replacement"/> describes its replacement in the migration
  /// table, and <paramref name="TakesValue"/> says whether the legacy parser reads a value from the next argument when
  /// the option has no colon. <paramref name="Description"/>, if given, is what DescribeReplacement says instead of
  /// "its replacement is" and <paramref name="Replacement"/>.
  /// </summary>
  private sealed record Entry(Handler Apply, string Replacement, bool TakesValue, string? Description = null);

  /// <summary>
  /// Describes what replaces the legacy option with this name, as in "its replacement is --verify-included-files", or
  /// returns null if there is no such option or Boogie has an option of that name.
  /// </summary>
  public static string? DescribeReplacement(string name) {
    if (!Entries.TryGetValue(name, out var entry) ||
        BoogieOptionRecognizer.Recognizes("/" + name, null, out _, out _) ||
        // Boogie documents /recursionBound, which it does not recognize.
        name == "recursionBound") {
      return null;
    }
    return entry.Description ?? $"its replacement is {entry.Replacement}";
  }

  private static readonly string[] DafnyExtensions =
    [DafnyFile.DafnyFileExtension, ".dfyi", DafnyFile.DafnyBinaryExtension, DooFile.Extension];

  public static Result Translate(IReadOnlyList<string> arguments) {
    var state = new State();
    var argsIndex = arguments.ToList().IndexOf("--args");
    var legacyArguments = argsIndex < 0 ? arguments : arguments.Take(argsIndex).ToList();
    if (argsIndex >= 0) {
      state.ProgramArguments.AddRange(arguments.Skip(argsIndex + 1));
    }

    var tokens = legacyArguments.Select(a => a.Trim()).ToList();
    for (var index = 0; index < tokens.Count; index++) {
      var argument = tokens[index];
      var next = index + 1 < tokens.Count ? tokens[index + 1] : null;
      if (argument.Length > 2 && argument.StartsWith("--")) {
        if (ReadNewOption(state, argument, next)) {
          index++;
        }
      } else if (argument.Length > 1 && (argument[0] == '/' || argument[0] == '-')) {
        var colon = argument.IndexOf(':');
        var name = NameOf(argument);
        var value = colon < 0 ? null : argument[(colon + 1)..];
        next = colon < 0 ? next : null;
        if (Entries.TryGetValue(name, out var entry)) {
          if (entry.TakesValue && colon < 0) {
            if (next == null) {
              state.Errors.Add(ExpectsAValue(argument));
              continue;
            }
            value = next;
            argument = $"{argument}:{next}";
            index++;
          }
          entry.Apply(state, new LegacyOption(name, value, argument));
        } else if (BoogieOptionRecognizer.Recognizes(argument, next, out var consumesNext, out var valid)) {
          if (consumesNext) {
            value = next;
            argument = $"{argument}:{next}";
            index++;
          }
          if (valid) {
            state.BoogieArguments.Add(argument);
          } else if (value == null) {
            state.Errors.Add(ExpectsAValue(argument));
          } else {
            InvalidArgument(state, new LegacyOption(name, value, argument));
          }
        } else if (argument[0] == '/' && Path.DirectorySeparatorChar == '/' &&
                   (File.Exists(argument) || Path.HasExtension(argument))) {
          // The legacy parser took an unknown /name on Unix for an absolute path.
          state.Files.Add(argument);
        } else {
          state.Errors.Add(UnknownArgument(name));
        }
      } else if (argument.Length > 0) {
        state.Files.Add(argument);
      }
    }

    if (state.InfoRequest != null) {
      return InfoFor(state.InfoRequest);
    }
    // A plugin's target is unknown here; the commands check it.
    var backend = SinglePassCodeGenerator.Plugin.GetCompilers(DafnyOptions.Default)
      .FirstOrDefault(b => b.TargetId == (state.Target ?? "cs"));
    foreach (var file in state.Files.Where(f => !IsDafnyInput(f))) {
      var extension = Path.GetExtension(file).ToLowerInvariant();
      if (extension == "") {
        state.Errors.Add(UnknownArgument(file));
      } else if (backend != null && !backend.SupportedExtensions.Contains(extension)) {
        state.Errors.Add($"*** Error: '{file}': Filename extension '{extension}' is not supported. Input files must " +
                         $"be Dafny programs (.dfy) or supported auxiliary files ({string.Join(", ", backend.SupportedExtensions)})");
      }
    }
    if (state.Errors.Any()) {
      return new Failure(string.Join(Environment.NewLine, state.Errors));
    }
    if (!state.Files.Any() &&
        !(state.MixedIn(CommonOptionBag.StdIn) ?? state.Options.Any(o => o.Option == CommonOptionBag.StdIn))) {
      return new Failure("*** Error: No input files were specified in command-line. " +
                         "Command-line arguments: " + string.Join(" ", arguments));
    }
    return BuildEquivalent(state);
  }

  /// <summary>
  /// Reads an option of the command-based CLI, such as --function-syntax:3 or --solver-log x.smt2, and keeps it for
  /// the translated commands. Returns whether it consumed <paramref name="next"/> as the option's value.
  /// </summary>
  private static bool ReadNewOption(State state, string argument, string? next) {
    var separator = argument.IndexOfAny([':', '=']);
    var name = separator < 0 ? argument : argument[..separator];
    var value = separator < 0 ? null : argument[(separator + 1)..];
    var option = NewOptionsByName.Value.GetValueOrDefault(name);
    if (option == null) {
      state.Errors.Add(UnknownArgument(argument));
      return false;
    }

    var consumed = false;
    if (value == null && next != null) {
      if (option.ValueType == typeof(bool)) {
        consumed = bool.TryParse(next, out _);
      } else {
        consumed = !next.StartsWith("-") || option.ValueType == typeof(IEnumerable<string>);
      }
      if (consumed) {
        value = next;
      }
    }
    if (value == null && option.ValueType != typeof(bool)) {
      state.Errors.Add($"*** Error: Option '{name}' expects a value.");
      return consumed;
    }
    if (option == CommonOptionBag.Target) {
      // It also picks the translator and the target-language files, as /compileTarget does.
      state.MixedInTarget = value;
      return consumed;
    }
    state.NewOptions.Add((name, value, consumed ? $"{argument} {next}" : argument));
    return consumed;
  }

  /// <summary>
  /// Every option of the command-based CLI, by name and alias. Where two commands have different options with the same
  /// name, the one of a command that a legacy command line translates to wins.
  /// </summary>
  private static readonly Lazy<Dictionary<string, Option>> NewOptionsByName = new(() => {
    var result = new Dictionary<string, Option>();
    void Visit(Command command) {
      foreach (var option in command.Options) {
        foreach (var alias in option.Aliases.Prepend(option.Name)) {
          result.TryAdd(alias, option);
        }
      }
      foreach (var subcommand in command.Subcommands) {
        Visit(subcommand);
      }
    }
    var translationTargets = new[] { "verify", "build", "run", "test", "translate", "resolve" };
    foreach (var command in DafnyNewCli.RootCommand.Subcommands.OrderBy(c => !translationTargets.Contains(c.Name))) {
      Visit(command);
    }
    return result;
  });

  private static Option? FindOption(Command command, string name) {
    return command.Options.FirstOrDefault(o => o.Name == name || o.Aliases.Contains(name));
  }

  /// <summary>
  /// Whether the translator knows the legacy option, as a Dafny option or as a Boogie option.
  /// </summary>
  internal static bool Handles(string argument) {
    return Entries.ContainsKey(NameOf(argument)) || BoogieOptionRecognizer.Recognizes(argument, null, out _, out _);
  }

  /// <summary>The name of a legacy option, as in compile for /compile:0.</summary>
  private static string NameOf(string argument) {
    var colon = argument.IndexOf(':');
    return colon < 0 ? argument[1..] : argument[1..colon];
  }

  private static string UnknownArgument(string name) {
    return $"*** Error: Command-line argument '{name}' is neither a recognized option nor a filename with a " +
           "supported extension (.dfy, .cs, .dll).";
  }

  private static string ExpectsAValue(string option) {
    return $"*** Error: \"{option}\" expects 1 argument";
  }

  private static Result InfoFor(string request) {
    switch (request) {
      case "version":
        return new Info(DafnyOptions.Default.Version);
      case "proverHelp":
        return new Info(Bpl.CommandLineOptions.FromArguments(TextWriter.Null).ProverHelp);
      case "attrHelp":
        return new Info("Dafny's attributes are documented at " +
                        "https://dafny.org/latest/DafnyRef/DafnyRef#sec-attributes");
      default:
        return new Info(MigrationTable() + Environment.NewLine + DafnyOptions.Default.BoogieOptionHelp);
    }
  }

  /// <summary>
  /// The legacy options and their replacements in the command-based CLI, generated from the translation itself.
  /// </summary>
  private static string MigrationTable() {
    var result = new StringBuilder();
    result.AppendLine("The legacy command-line interface was removed: the command line starts with a command now. Run");
    result.AppendLine("'dafny --help' to see the commands, and 'dafny <command> --help' to see the options of one. For a");
    result.AppendLine("legacy command line, Dafny prints the equivalent command, with the flags that keep the legacy");
    result.AppendLine("defaults.");
    result.AppendLine();
    result.AppendLine("Flags that keep the legacy defaults: " +
                      string.Join(" ", LegacyDefaults.SelectMany(d => Render(d.Option, d.Value))));
    var unsupported = NotSupportedByVerify.Select(n => "/" + n).ToList();
    result.Append(Wrap("Boogie's other options, listed below the table, are passed with --boogie, for example " +
                       "--boogie=/trace. 'dafny build', 'run', 'test' and 'translate' support all of them, and " +
                       "'dafny verify' all but " + string.Join(", ", unsupported[..^1]) + " and " + unsupported[^1] +
                       "."));
    result.AppendLine();
    var rows = Entries.Where(e => e.Key is not ("main" or "?")).OrderBy(e => e.Key, StringComparer.OrdinalIgnoreCase)
      .Select(e => (Legacy: "/" + e.Key + (e.Value.TakesValue ? ":<value>" : ""), e.Value.Replacement)).ToList();
    var width = rows.Max(r => r.Legacy.Length) + 2;
    result.AppendLine("Legacy option".PadRight(width + 2) + "Replacement");
    foreach (var (legacy, replacement) in rows) {
      result.AppendLine("  " + legacy.PadRight(width) + replacement);
    }
    return result.ToString();
  }

  /// <summary>Breaks the text into lines of at most 110 characters, at spaces.</summary>
  private static string Wrap(string text) {
    var result = new StringBuilder();
    var line = new StringBuilder();
    foreach (var word in text.Split(' ')) {
      if (line.Length > 0 && line.Length + 1 + word.Length > 110) {
        result.AppendLine(line.ToString());
        line.Clear();
      }
      line.Append(line.Length > 0 ? " " : "").Append(word);
    }
    return result.AppendLine(line.ToString()).ToString();
  }

  /// <summary>
  /// The flags that keep the legacy defaults where the command-based CLI's differ, and whether a command needs each,
  /// given whether it verifies: a legacy option can turn a legacy default off, and so can an option of the
  /// command-based CLI that cannot be combined with it. A value given for the same option replaces the flag in
  /// Deduplicate.
  /// </summary>
  private static readonly (Option Option, string? Value, Func<State, bool, bool> Needed)[] LegacyDefaults = [
    (CommonOptionBag.AllowAxioms, null, (s, _) => s.AllowAxioms),
    (CommonOptionBag.AllowWarnings, null,
      (s, _) => !s.WarningsAsErrors && s.MixedIn(CommonOptionBag.WarnAsErrors) != true),
    (CommonOptionBag.RelaxDefiniteAssignment, null,
      (s, _) => s.DefiniteAssignment == 1 && s.MixedIn(CommonOptionBag.EnforceDeterminism) != true),
    (BoogieOptionBag.VerificationTimeLimit, "0", (_, verifying) => verifying),
    (BoogieOptionBag.Cores, "1", (_, verifying) => verifying),
    (Snippets.ShowSnippets, "false", (_, _) => true),
    (CommonOptionBag.Verbose, null, (s, _) => s.Verbose)
  ];

  private static Result BuildEquivalent(State s) {
    if (s.PrintIncludesRaw != null) {
      // --print-includes does what /noResolve and /noTypecheck added to /printIncludes.
      var parsedOnly = s.BoogieArguments.RemoveAll(a => NameOf(a) is "noResolve" or "noTypecheck") > 0;
      if (!parsedOnly) {
        s.Notes.Add($"{ResolveCommand.PrintIncludes.Name} only parses the program, so unlike {s.PrintIncludesRaw}, it " +
                    "reports no resolution errors");
      }
    }
    var verify = !s.NoVerify && s.DafnyVerify;
    var compile = s.Compile ?? 1;
    var target = s.Target ?? "cs";
    var commands = new List<Line>();
    // Whether the two commands are the halves of one legacy run: the first verifies and the second does the rest.
    var halves = false;

    // The legacy pipeline compiles when verification succeeded and /compile is 1 or 3, whatever verification found
    // when /compile is 2 or 4, and writes target code without compiling it for /spillTargetCode 2 (if verified) or 3.
    if (verify) {
      switch (compile) {
        case 0 when s.Spill >= 3:
          commands.Add(CommandFor(s, "verify"));
          commands.Add(Translation(s, target, noVerify: true));
          halves = true;
          break;
        case 0 when s.Spill == 2:
          commands.Add(Translation(s, target, noVerify: false));
          break;
        case 0:
          commands.Add(CommandFor(s, "verify"));
          break;
        case 1:
          commands.Add(CommandFor(s, "build"));
          break;
        case 2:
          commands.Add(CommandFor(s, "verify"));
          commands.Add(CommandFor(s, "build", noVerify: true));
          halves = true;
          break;
        case 3:
          commands.Add(CommandFor(s, s.RunAllTests ? "test" : "run"));
          break;
        default:
          commands.Add(CommandFor(s, "verify"));
          commands.Add(CommandFor(s, s.RunAllTests ? "test" : "run", noVerify: true));
          halves = true;
          break;
      }
      if (compile is 1 or 3 && s.Spill >= 3) {
        commands.Add(Translation(s, target, noVerify: true));
      }
    } else if (compile is 2 or 4) {
      commands.Add(CommandFor(s, compile == 2 ? "build" : s.RunAllTests ? "test" : "run", noVerify: true));
    } else if (s.Spill >= 3) {
      commands.Add(Translation(s, target, noVerify: true));
    } else if (s.DafnyVerify) {
      // /noVerify: the legacy CLI translates to Boogie, prints it if asked, and compiles nothing,
      // even for /compile:1 and /compile:3.
      if (s.Compile is 1 or 3) {
        s.Notes.Add($"/compile:{s.Compile} compiles nothing together with /noVerify");
      }
      commands.Add(CommandFor(s, "verify", dryRun: true));
    } else {
      commands.Add(CommandFor(s, "resolve"));
    }

    // Halves need a note only for what neither renders, and only the second's, which compiles.
    var covered = halves ? commands.SelectMany(c => c.Rendered).ToHashSet() : null;
    foreach (var (key, note) in (halves ? Enumerable.Reverse(commands) : commands).SelectMany(c => c.LeftOut)) {
      if (covered == null || covered.Add(key)) {
        s.Notes.Add(note);
      }
    }
    // Without a file, 'dafny run' fails instead, as its note says.
    if (commands.Count(c => c.Arguments.Contains(CommonOptionBag.StdIn.Name) &&
                            (c.Arguments[0] != "run" || s.Files.Any())) > 1) {
      s.Notes.Add("both commands read the program from standard input");
    }
    foreach (var (_, _, raw) in s.NewOptions.Where(o => !s.UsedNewOptions.Contains(o.Name))) {
      s.Errors.Add($"*** Error: {raw} is not an option of " +
                   $"'dafny {string.Join("' or 'dafny ", commands.Select(c => c.Arguments[0]))}'.");
    }
    if (s.Errors.Any()) {
      return new Failure(string.Join(Environment.NewLine, s.Errors.Distinct()));
    }
    return new Equivalent(commands.Select(c => c.Arguments).ToList(), s.Notes.Distinct().ToList());
  }

  private static Line Translation(State s, string target, bool noVerify) {
    var command = FindCommand("translate")?.Subcommands.FirstOrDefault(c => c.Name == target);
    if (command == null) {
      s.Errors.Add($"*** Error: No translator found for target '{target}'.");
      return new Line(["translate", target], [], []);
    }
    return Arguments(s, command, "translate", ["translate", target], noVerify, dryRun: false);
  }

  private static Line CommandFor(State s, string name, bool noVerify = false, bool dryRun = false) {
    var command = FindCommand(name) ?? throw new InvalidOperationException($"Command {name} does not exist");
    return Arguments(s, command, name, [name], noVerify, dryRun);
  }

  private static Command? FindCommand(string name) {
    return DafnyNewCli.RootCommand.Subcommands.FirstOrDefault(c => c.Name == name);
  }

  private static Line Arguments(State s, Command command, string name, List<string> result, bool noVerify,
    bool dryRun) {
    var rendered = new HashSet<string>();
    var leftOut = new List<(string Key, string Note)>();
    var verifying = name == "verify" && !dryRun || (name is "build" or "run" or "test" or "translate" && !noVerify);
    var dafnyInputs = s.Files.Where(IsDafnyInput).ToList();
    var otherInputs = s.Files.Where(f => !IsDafnyInput(f)).ToList();
    var acceptsOtherInputs = name is "build" or "run" or "test" or "translate";
    if (!acceptsOtherInputs && otherInputs.Any()) {
      leftOut.Add((string.Join(", ", otherInputs),
        $"'dafny {name}' does not use the target-language files {string.Join(", ", otherInputs)}"));
      otherInputs = [];
    } else {
      rendered.Add(string.Join(", ", otherInputs));
    }

    var inputs = dafnyInputs.Concat(otherInputs).ToList();
    if (name != "run") {
      result.AddRange(inputs);
    } else if (inputs.Any()) {
      result.Add(inputs[0]);
      foreach (var other in inputs.Skip(1)) {
        result.Add(RunCommand.Inputs.Name);
        result.Add(other);
      }
    } else {
      s.Notes.Add("'dafny run' reads the program from a file, not from standard input");
    }

    var options = new List<(Option Option, string? Value, string? Raw)>();
    void Default(Option option, string? value = null) => options.Add((option, value, null));

    foreach (var (option, value, _) in LegacyDefaults.Where(d => d.Needed(s, verifying))) {
      Default(option, value);
    }
    if (s.DefiniteAssignment == 3) {
      Default(CommonOptionBag.EnforceDeterminism);
    }
    if (name == "translate" && !s.UseRuntimeLib) {
      Default(CommonOptionBag.IncludeRuntimeOption);
    }
    if (name != "translate" && s.UseRuntimeLib) {
      Default(CommonOptionBag.IncludeRuntimeOption, "false");
    }
    if (noVerify) {
      Default(BoogieOptionBag.NoVerify);
    }
    if (dryRun) {
      Default(VerifyCommand.DryRun);
    }
    if (s.Target != null && name is "build" or "run" or "test") {
      Default(CommonOptionBag.Target, s.Target);
    }
    if (s.Output != null) {
      Default(name == "run" ? CommonOptionBag.BuildFile : CommonOptionBag.Output, s.Output);
    }
    // The commands delete the Java sources without --spill-translation; the legacy CLI kept them.
    if ((s.Spill >= 1 || s.Target == "java") && name is "build" or "run" or "test") {
      Default(CommonOptionBag.SpillTranslation);
    }
    if (s.RunAllTests && name is "build" or "translate") {
      options.Add((RunAllTestsMainMethod.IncludeTestRunner, null, s.RunAllTestsRaw));
    }

    options.AddRange(s.Options.Select(o => (o.Option, o.Value, (string?)o.Raw)));
    foreach (var boogieArgument in s.BoogieArguments) {
      if (name == "verify" && NotSupportedByVerify.Contains(NameOf(boogieArgument))) {
        s.Notes.Add($"{boogieArgument} is dropped: 'dafny verify' does not support it, unlike 'dafny build', 'run', " +
                    "'test' and 'translate'");
        continue;
      }
      if (name == "verify" && NameOf(boogieArgument) == "trace") {
        s.Notes.Add($"'dafny verify' prints less for {boogieArgument}; {CommonOptionBag.ProgressOption.Name} Batch prints the " +
                    "time, resource use and outcome of each assertion batch");
      }
      options.Add((BoogieOptionBag.BoogieArguments, BoogiePart(boogieArgument), boogieArgument));
    }
    // Options written for the command-based CLI come last, so that they win over the legacy defaults.
    foreach (var (newName, value, _) in s.NewOptions) {
      var option = FindOption(command, newName);
      if (option != null) {
        options.Add((option, value, null));
        s.UsedNewOptions.Add(newName);
      }
    }

    foreach (var (option, value, raw) in Deduplicate(options)) {
      // Some commands have their own option of the same name, such as --include-runtime on build and on translate.
      var own = FindOption(command, option.Name);
      if (own != null) {
        result.AddRange(Render(own, value));
        if (raw != null) {
          rendered.Add(raw);
        }
      } else if (raw != null) {
        leftOut.Add((raw, $"{raw} is dropped: 'dafny {name}' has no option for it"));
      }
    }

    if (name == "run" && s.ProgramArguments.Any()) {
      result.Add("--");
      result.AddRange(s.ProgramArguments);
    }
    return new Line(result, rendered, leftOut);
  }

  /// <summary>The Boogie options that only the pipeline of build, run, test and translate supports.</summary>
  private static readonly string[] NotSupportedByVerify = [
    "env", "errorTrace", "mv", "noResolve", "noTypecheck", "printVerifiedProceduresCount", "randomizeVcIterations",
    "randomSeedIterations", "smoke", "smokeTimeout", "traceCaching", "tracePOs", "traceTimes", "vcsAssumeMult",
    "vcsFinalAssertTimeout", "vcsKeepGoingTimeout", "vcsMaxCost", "vcsMaxKeepGoingSplits", "vcsMaxSplits",
    "vcsPathCostMult", "vcsPathJoinMult", "vcsPathSplitMult", "verifySeparately", "verifySnapshots", "wait",
    "warnVacuousProofs", "xml"
  ];

  /// <summary>
  /// A legacy Boogie argument as one part of the value of --boogie, which splits that value at spaces and removes the
  /// quotes around a part: double quotes enclose the argument, except for its double quotes, which single quotes do.
  /// </summary>
  private static string BoogiePart(string argument) {
    return argument.IndexOfAny([' ', '"', '\'']) < 0 ? argument
      : string.Join("'\"'", argument.Split('"').Select(part => $"\"{part}\""));
  }

  private static bool IsDafnyInput(string file) {
    return DafnyExtensions.Contains(Path.GetExtension(file).ToLowerInvariant());
  }

  /// <summary>
  /// Keeps the last value of a single-valued option, as the legacy parser does, and every value of a list option.
  /// Options are compared by name, because different commands can have different options of the same name.
  /// </summary>
  private static IEnumerable<(Option Option, string? Value, string? Raw)> Deduplicate(
    List<(Option Option, string? Value, string? Raw)> options) {
    for (var index = 0; index < options.Count; index++) {
      var option = options[index].Option;
      var isList = option.ValueType != typeof(string) && typeof(IEnumerable).IsAssignableFrom(option.ValueType);
      if (isList || !options.Skip(index + 1).Any(o => o.Option.Name == option.Name)) {
        yield return options[index];
      }
    }
  }

  private static IEnumerable<string> Render(Option option, string? value) {
    if (option == BoogieOptionBag.BoogieArguments) {
      return new[] { $"{option.Name}={value}" };
    }
    if (option.ValueType == typeof(bool)) {
      return value == null || bool.TryParse(value, out var on) && on
        ? new[] { option.Name }
        : new[] { $"{option.Name}:{value}" };
    }
    return new[] { option.Name, value ?? "" };
  }

  private static string? ParseBool(string? value) {
    return value switch {
      null or "1" or "true" => "true",
      "0" or "false" => "false",
      _ => null
    };
  }

  private static void InvalidArgument(State s, LegacyOption o) {
    s.Errors.Add($"*** Error: Invalid argument \"{o.Value}\" to option {o.Name}");
  }

  /// <summary>Reads the option's value as an integer from 0 to <paramref name="maximum"/>, reporting it as invalid if not.</summary>
  private static bool TryInt(State s, LegacyOption o, int maximum, out int value) {
    if (int.TryParse(o.Value, out value) && 0 <= value && value <= maximum) {
      return true;
    }
    InvalidArgument(s, o);
    return false;
  }

  /// <summary>A boolean option. <paramref name="takesValue"/> is true for the legacy options that require 0 or 1.</summary>
  private static Entry Bool(Option<bool> option, bool takesValue = true) => new((s, o) => {
    var value = ParseBool(o.Value);
    if (value == null) {
      InvalidArgument(s, o);
    } else {
      s.Add(option, value, o);
    }
  }, option.Name, takesValue);

  /// <summary>A legacy flag, which takes no value.</summary>
  private static Entry Switch(Option<bool> option) => Bool(option, takesValue: false);

  private static Entry Value(Option option, Func<string, string?>? convert = null, string? replacement = null) => new((s, o) => {
    var value = o.Value == null ? null : convert == null ? o.Value : convert(o.Value);
    if (value == null) {
      InvalidArgument(s, o);
    } else {
      s.Add(option, value, o);
    }
  }, replacement ?? $"{option.Name} <value>", true);

  private static Entry Int(int maximum, string replacement, Action<State, int> apply) => new((s, o) => {
    if (TryInt(s, o, maximum, out var value)) {
      apply(s, value);
    }
  }, replacement, true);

  private static Entry Custom(string replacement, bool takesValue, Handler apply) => new(apply, replacement, takesValue);

  /// <summary>
  /// One of the values of a legacy option: the option of the command-based CLI that replaces it, if any, with that
  /// option's value; none for the command-based CLI's default; or removed.
  /// </summary>
  private sealed record Case(string[] Values, Option? Option = null, string? OptionValue = null, bool Removed = false);

  private static Entry Choice(params Case[] cases) {
    string Describe(Case c) {
      var values = c.Values.Length == 1 ? c.Values[0] : string.Join(", ", c.Values[..^1]) + " and " + c.Values[^1];
      var replacement = c.Removed ? "removed" : c.Option == null ? "the default" :
        c.Option.Name + (c.OptionValue == null ? "" : " " + c.OptionValue);
      return $"{values}: {replacement}";
    }
    return new((s, o) => {
      var match = cases.FirstOrDefault(c => c.Values.Contains(o.Value));
      if (match == null) {
        InvalidArgument(s, o);
      } else if (match.Removed) {
        Remove(s, o, NoEquivalent);
      } else if (match.Option != null) {
        s.Add(match.Option, match.OptionValue, o);
      }
    }, string.Join("; ", cases.Select(Describe)), true);
  }

  private const string NoEquivalent = "the command-based CLI has no equivalent";

  private static void Remove(State s, LegacyOption o, string reason) {
    s.Notes.Add($"{o.Raw} was removed: {reason}");
  }

  /// <summary>An option that had an effect, which the command-based CLI does not offer.</summary>
  private static Entry Removed(string reason, bool takesValue = false) =>
    new((s, o) => Remove(s, o, reason), $"removed: {reason}", takesValue, $"it was removed: {reason}");

  /// <summary>An option that had no effect, or none that the command-based CLI misses.</summary>
  private static Entry Dropped(string reason, bool takesValue = false) =>
    new((s, o) => s.Notes.Add($"{o.Raw} is dropped: {reason}"), $"dropped: {reason}", takesValue, $"leave it out: {reason}");

  private static Entry Request(string request, string replacement) =>
    new((s, _) => s.InfoRequest ??= request, replacement, false);

  private static readonly Dictionary<string, Entry> Entries = new() {
    // Modes
    ["compile"] = Int(4, "0: verify; 1: build; 2: verify then build --no-verify; 3: run; 4: verify then run --no-verify",
      (s, v) => s.Compile = v),
    ["noVerify"] = Custom("verify --dry-run; build, run, test and translate take --no-verify", false,
      (s, _) => s.NoVerify = true),
    ["dafnyVerify"] = Int(1, "0: resolve", (s, v) => s.DafnyVerify = v == 1),
    ["spillTargetCode"] = Int(int.MaxValue, "1: --spill-translation; 2: translate <target>; 3: verify then translate --no-verify",
      (s, v) => s.Spill = v),
    ["compileTarget"] = Custom($"{CommonOptionBag.Target.Name} <target>, or translate <target>", true,
      (s, o) => s.CompileTarget = o.Value),
    ["out"] = Custom($"{CommonOptionBag.Output.Name} <file>; run takes {CommonOptionBag.BuildFile.Name}", true,
      (s, o) => s.Output = o.Value),
    ["Main"] = Value(RunCommand.MainOverride, replacement: $"{RunCommand.MainOverride.Name} <method> (run)"),
    ["main"] = Value(RunCommand.MainOverride, replacement: $"{RunCommand.MainOverride.Name} <method> (run)"),
    ["compileVerbose"] = Int(1, $"1 (the legacy default): {CommonOptionBag.Verbose.Name}", (s, v) => s.Verbose = v == 1),
    ["runAllTests"] = Custom($"1: test, or translate <target> {RunAllTestsMainMethod.IncludeTestRunner.Name}", true,
      (s, o) => {
        if (TryInt(s, o, 1, out var value)) {
          s.RunAllTests = value == 1;
          s.RunAllTestsRaw = o.Raw;
        }
      }),
    ["print"] = Value(DeveloperOptionBag.BoogiePrint),

    // Options whose legacy default differs from the command-based CLI's
    ["allowAxioms"] = Int(1, $"1 (the legacy default): {CommonOptionBag.AllowAxioms.Name}",
      (s, v) => s.AllowAxioms = v == 1),
    ["warningsAsErrors"] = Custom($"the default, without {CommonOptionBag.AllowWarnings.Name}", false,
      (s, _) => s.WarningsAsErrors = true),
    ["definiteAssignment"] = Custom($"1 (the legacy default): {CommonOptionBag.RelaxDefiniteAssignment.Name}; " +
                                    $"3: {CommonOptionBag.EnforceDeterminism.Name}; 4: the default; 0 and 2: removed", true,
      (s, o) => {
        if (!TryInt(s, o, 4, out var value)) {
          return;
        }
        if (value is 0 or 2) {
          Remove(s, o, $"the levels are {CommonOptionBag.RelaxDefiniteAssignment.Name} (1), the default (4) and " +
                       $"{CommonOptionBag.EnforceDeterminism.Name} (3)");
        }
        s.DefiniteAssignment = value is 0 or 2 ? 1 : value;
      }),
    ["timeLimit"] = Value(BoogieOptionBag.VerificationTimeLimit,
      replacement: $"{BoogieOptionBag.VerificationTimeLimit.Name} <seconds>"),
    ["vcsCores"] = Value(BoogieOptionBag.Cores, replacement: $"{BoogieOptionBag.Cores.Name} <count>"),
    ["showSnippets"] = Bool(Snippets.ShowSnippets),
    ["useRuntimeLib"] = Custom($"{CommonOptionBag.IncludeRuntimeOption.Name}:false", false,
      (s, _) => s.UseRuntimeLib = true),

    // Boogie options that the commands set through their own options
    ["rlimit"] = Value(BoogieOptionBag.SolverResourceLimit),
    ["errorLimit"] = Value(BoogieOptionBag.VerificationErrorLimit),
    ["vcsSplitOnEveryAssert"] = Switch(BoogieOptionBag.IsolateAssertions),
    ["proverLog"] = Value(BoogieOptionBag.SolverLog),
    ["proverOpt"] = Value(BoogieOptionBag.SolverOption),
    ["proverDll"] = Value(BoogieOptionBag.SolverPlugin),
    ["printPassive"] = Value(DeveloperOptionBag.PassivePrint),
    ["printSplit"] = Value(DeveloperOptionBag.SplitPrint),
    ["printPruned"] = Value(DeveloperOptionBag.SplitPrint),
    ["enhancedErrorMessages"] = Choice(new(["1"]), new(["0"], Removed: true)),
    ["vcsLoad"] = Custom($"{BoogieOptionBag.Cores.Name} <100 * value>%", true, (s, o) => {
      if (double.TryParse(o.Value, NumberStyles.Float, CultureInfo.InvariantCulture, out var load) && 0 <= load && load < 3) {
        s.Add(BoogieOptionBag.Cores, Math.Round(load * 100, 6).ToString(CultureInfo.InvariantCulture) + "%", o);
      } else {
        InvalidArgument(s, o);
      }
    }),
    ["useBaseNameForFileName"] = Switch(CommonOptionBag.UseBaseFileName),

    // Dafny options with a new spelling
    ["deprecation"] = Choice(new(["0"], CommonOptionBag.AllowDeprecation), new(["1", "2"])),
    ["printTooltips"] = Switch(CommonOptionBag.ShowHints),
    ["trackPrintEffects"] = Bool(PrintStmt.TrackPrintEffectsOption),
    ["warnShadowing"] = Switch(CommonOptionBag.WarnShadowing),
    ["verifyAllModules"] = Switch(CommonOptionBag.VerifyIncludedFiles),
    ["emitUncompilableCode"] = Switch(CommonOptionBag.EmitUncompilableCode),
    ["functionSyntax"] = Value(Function.FunctionSyntaxOption),
    ["quantifierSyntax"] = Value(CommonOptionBag.QuantifierSyntax),
    ["warnMissingConstructorParentheses"] = Switch(CommonOptionBag.WarnMissingConstructorParenthesis),
    // The spelling in the legacy help, which the legacy parser rejected.
    ["warnMissingConstructorParenthesis"] = Switch(CommonOptionBag.WarnMissingConstructorParenthesis),
    ["autoTriggers"] = Choice(new(["0"], CommonOptionBag.ManualTriggerOption), new(["1"])),
    ["noNLarith"] = Switch(CommonOptionBag.DisableNonLinearArithmetic),
    ["induction"] = Choice(new(["1"], CommonOptionBag.ManualLemmaInduction), new(["4"]), new(["0", "2", "3"], Removed: true)),
    ["stdin"] = Switch(CommonOptionBag.StdIn),
    ["extractCounterexample"] = Switch(CommonOptionBag.ExtractCounterexample),
    ["showProofObligationExpressions"] = Switch(CommonOptionBag.ShowProofObligationExpressions),
    ["testContracts"] = Choice(new(["Externs"], CommonOptionBag.TestAssumptions, "Externs"),
      new(["TestedExterns"], Removed: true)),
    ["diagnosticsFormat"] = Choice(new(["json"], CommonOptionBag.JsonDiagnostics), new(["text"])),
    ["readsClausesOnMethods"] = Bool(MethodOrConstructor.ReadsClausesOnMethods),
    ["legacyModuleNames"] = Bool(ModuleDefinition.LegacyModuleNames),
    ["legacyDataConstructors"] = Bool(JavaBackend.LegacyDataConstructors),
    ["optimizeErasableDatatypeWrapper"] = Bool(CommonOptionBag.OptimizeErasableDatatypeWrapper),
    ["verificationLogger"] = Value(CommonOptionBag.VerificationLogFormat),
    ["unicodeChar"] = Bool(CommonOptionBag.UnicodeCharacters),
    ["typeSystemRefresh"] = Bool(CommonOptionBag.TypeSystemRefresh),
    ["generalTraits"] = Value(CommonOptionBag.GeneralTraits),
    ["generalNewtypes"] = Bool(CommonOptionBag.GeneralNewtypes),
    ["titrace"] = Bool(CommonOptionBag.TypeInferenceDebug),
    ["ntitrace"] = Bool(CommonOptionBag.NewTypeInferenceDebug),
    ["standardLibraries"] = Bool(CommonOptionBag.UseStandardLibraries),
    ["plugin"] = Value(CommonOptionBag.PluginOption),
    ["dprelude"] = Value(CommonOptionBag.Prelude),
    ["library"] = Value(CommonOptionBag.Libraries),
    ["rprint"] = Value(DeveloperOptionBag.ResolvedPrint),
    ["dprint"] = Value(DeveloperOptionBag.PrintOption),
    ["printMode"] = Value(Printer.PrintMode, v => v switch {
      "Everything" => "Everything",
      "NoIncludes" => "NoIncludes",
      "NoGhost" => "NoGhostOrIncludes",
      "DllEmbed" => "Serialization",
      _ => null
    }, $"{Printer.PrintMode.Name} <mode> (NoGhost is NoGhostOrIncludes, DllEmbed is Serialization)"),
    ["defaultFunctionOpacity"] = Value(CommonOptionBag.DefaultFunctionOpacity),
    ["warnContradictoryAssumptions"] = Switch(CommonOptionBag.WarnContradictoryAssumptions),
    ["warnRedundantAssumptions"] = Switch(CommonOptionBag.WarnRedundantAssumptions),
    ["suggestProofRefactoring"] = Switch(CommonOptionBag.SuggestProofRefactoring),
    ["compileSuffix"] = Bool(CommonOptionBag.AddCompileSuffix),

    // Options without a command-based equivalent.
    ["view"] = Removed(NoEquivalent, takesValue: true),
    ["coverage"] = Removed(NoEquivalent, takesValue: true),
    ["noCheating"] = Removed(NoEquivalent, takesValue: true),
    ["inductionHeuristic"] = Removed(NoEquivalent, takesValue: true),
    ["noIncludes"] = Removed(NoEquivalent),
    ["noExterns"] = Removed(NoEquivalent),
    ["arith"] = Removed(NoEquivalent, takesValue: true),
    ["autoReqPrint"] = Removed(NoEquivalent, takesValue: true),
    ["stats"] = Removed(NoEquivalent),
    ["funcCallGraph"] = Removed(NoEquivalent),
    ["separateModuleOutput"] = Removed(NoEquivalent),
    ["rewriteFocalPredicates"] = Removed(NoEquivalent, takesValue: true),
    ["optimizeResolution"] = Removed(NoEquivalent, takesValue: true),
    ["disableScopes"] = Removed(NoEquivalent),

    ["check"] = Dropped("it only applies to 'dafny format', which takes --check"),
    ["noAutoReq"] = Dropped("it has no effect"),
    ["optimize"] = Dropped("it has no effect"),
    ["pmtrace"] = Dropped("it was documented but never implemented"),
    ["recursionBound"] = Dropped("Boogie documents it but never implemented it", takesValue: true),

    ["printIncludes"] = Custom($"Immediate or Transitive: resolve {ResolveCommand.PrintIncludes.Name} <value>, which only parses",
      true, (s, o) => {
        if (o.Value is not ("None" or "Immediate" or "Transitive")) {
          InvalidArgument(s, o);
        } else if (o.Value != "None") {
          s.Add(ResolveCommand.PrintIncludes, o.Value, o);
          s.PrintIncludesRaw = o.Raw;
          s.Compile = 0;
          s.DafnyVerify = false;
        }
      }),

    ["version"] = Request("version", "--version; /version still answers"),
    ["help"] = Request("help", "--help; /help prints this table"),
    ["?"] = Request("help", "--help; /help prints this table"),
    ["attrHelp"] = Request("attrHelp", "the reference manual"),
    ["proverHelp"] = Request("proverHelp", BoogieOptionBag.SolverOptionHelp.Name),
  };

  /// <summary>
  /// Uses Boogie's own option parser, which remains when Dafny's legacy options are gone, to decide whether a
  /// legacy argument is a Boogie option.
  /// </summary>
  private sealed class BoogieOptionRecognizer : Bpl.CommandLineOptions {
    private bool recognized;
    private bool invalid;
    private bool consumedNext;
    private int parsedOptions;

    private BoogieOptionRecognizer() : base(TextWriter.Null, new Bpl.ConsolePrinter()) {
    }

    /// <summary>
    /// Whether the argument is a Boogie option, whether that option takes <paramref name="next"/> as its value, and
    /// whether its value is valid.
    /// </summary>
    public static bool Recognizes(string argument, string? next, out bool consumesNext, out bool valid) {
      var recognizer = new BoogieOptionRecognizer();
      recognizer.Parse(next == null ? [argument] : [argument, next]);
      consumesNext = next != null && recognizer.consumedNext;
      valid = !recognizer.invalid;
      return recognizer.recognized;
    }

    protected override bool ParseOption(string name, Bpl.CommandLineParseState ps) {
      if (parsedOptions++ > 0) {
        // The next argument was not consumed and is being parsed as an option itself.
        return true;
      }
      recognized = base.ParseOption(name, ps);
      consumedNext = !ps.hasColonArgument && ps.nextIndex > ps.i;
      return true;
    }

    protected override void AddFile(string file, Bpl.CommandLineParseState ps) {
    }

    // Boogie's version opens the files that options such as /xml and /printModelToFile name.
    public override void ApplyDefaultOptions() {
    }

    protected override Bpl.CommandLineParseState InitializeCommandLineParseState(string[] args) {
      return new SilentParseState(args, this);
    }

    private sealed class SilentParseState(string[] args, BoogieOptionRecognizer owner)
      : Bpl.CommandLineParseState(args, "dafny") {
      public override void Error(string message, params string[] args) {
        owner.invalid = true;
      }
    }
  }
}
