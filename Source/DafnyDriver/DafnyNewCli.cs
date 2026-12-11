#nullable enable
using System;
using System.Collections;
using System.Collections.Generic;
using System.CommandLine;
using System.CommandLine.Help;
using System.CommandLine.Invocation;
using System.Diagnostics;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Threading;
using System.Threading.Tasks;
using DafnyCore;
using DafnyDriver.Commands;
using Microsoft.Boogie;
using Microsoft.Dafny.Compilers;
using Microsoft.Dafny.LanguageServer;

namespace Microsoft.Dafny;

public static class DafnyNewCli {
  public const string ToolchainDebuggingHelpName = "--help-internal";
  public static readonly RootCommand RootCommand = new("The Dafny CLI enables working with Dafny, a verification-aware programming language. Use 'dafny -?' to see help for the previous CLI format.");

  private static void AddCommand(Command command) {
    RootCommand.Add(command);
    RootCommand.TreatUnmatchedTokensAsErrors = false;
  }

  static DafnyNewCli() {
    DafnyFile.RegisterExtensionHandler(DafnyProject.Extension, (options, fileSystem, reporter, uri, uriOrigin, asLibrary) => HandleDafnyProject(fileSystem, options, reporter, uri, uriOrigin, asLibrary));
    AddCommand(ResolveCommand.Create());
    AddCommand(VerifyCommand.Create());
    AddCommand(BuildCommand.Create());
    AddCommand(RunCommand.Create());
    AddCommand(TranslateCommand.Create());
    AddCommand(FormatCommand.Create());
    AddCommand(DocCommand.Create());
    AddCommand(MeasureComplexityCommand.Create());
    AddCommand(ServerCommand.Instance);
    AddCommand(TestCommand.Create());
    AddCommand(GenerateTestsCommand.Create());
    AddCommand(DeadCodeCommand.Create());
    AddCommand(AuditCommand.Create());
    AddCommand(CoverageReportCommand.Create());
    AddCommand(DocumentationCommand.Create());
    AddCommand(ExtractCommand.Create());

    OptionRegistry.CheckOptionsAreKnown(AllOptions);

    AddDeveloperHelp(RootCommand);
    RootCommand.Add(new Directive("parse") { Action = new DiagramDirective().Action });
  }

  public delegate Task<int> ContinueWithOptions(DafnyOptions dafnyOptions, ParseResult parseResult);
  public static void SetHandlerUsingDafnyOptionsContinuation(Command command, ContinueWithOptions continuation) {

    async Task<int> Handle(ParseResult parseResult, CancellationToken cancellationToken) {
      var configuration = (DafnyInvocationConfiguration)parseResult.InvocationConfiguration;
      var dafnyOptions = new DafnyOptions(configuration.Input, configuration.Output, configuration.Error);
      dafnyOptions.Environment =
        "Command-line arguments: " + string.Join(" ", parseResult.Tokens.Select(t => t.Value).
          Where(s => !string.IsNullOrEmpty(s)));
      dafnyOptions.ShowEnv = ExecutionEngineOptions.ShowEnvironment.Never;
      var optionValues = new Dictionary<Option, object>();
      var options = new Options(optionValues, new Dictionary<Argument, object>());
      dafnyOptions.Options = options;

      foreach (var argument in command.Arguments) {
        var result = parseResult.GetResult(argument)?.GetValueOrDefault<object>();
        if (result != null) {
          options.Arguments[argument] = result;
        }
      }

      ProcessOption(parseResult, CommonOptionBag.UseBaseFileName, dafnyOptions);
      dafnyOptions.ApplyBinding(CommonOptionBag.UseBaseFileName);

      var singleFile = parseResult.GetValue(DafnyCommands.FileArgument);
      if (singleFile != null) {
        if (!await ProcessFile(dafnyOptions, singleFile)) {
          return (int)ExitValue.PREPROCESSING_ERROR;
        }
      }
      var files = parseResult.GetValue(DafnyCommands.FilesArgument);
      if (files != null) {
        foreach (var file in files) {
          if (!await ProcessFile(dafnyOptions, file)) {
            return (int)ExitValue.PREPROCESSING_ERROR;
          }
        }
      }

      ProcessOption(parseResult, DafnyProject.FindProjectOption, dafnyOptions);
      var firstFile = dafnyOptions.CliRootSourceUris.FirstOrDefault();
      if (dafnyOptions.DafnyProject == null && dafnyOptions.Get(DafnyProject.FindProjectOption) && firstFile != null) {
        var opener = new ProjectFileOpener(OnDiskFileSystem.Instance, Token.Cli);
        var project = await opener.TryFindProject(firstFile);
        if (project != null) {
          await project.Validate(dafnyOptions.OutputWriter, AllOptions);
        }
        dafnyOptions.DafnyProject = project;
      }

      foreach (var option in command.Options) {
        if (option == CommonOptionBag.UseBaseFileName || option == DafnyProject.FindProjectOption) {
          continue;
        }
        ProcessOption(parseResult, option, dafnyOptions);
      }

      foreach (var option in command.Options) {
        try {
          dafnyOptions.ApplyBinding(option);
        } catch (Exception e) {
          await dafnyOptions.OutputWriter.Status(
            $"Invalid value for option {option.NameWithoutDashes()}: {e.Message}");
          return (int)ExitValue.PREPROCESSING_ERROR;
        }
      }

      dafnyOptions.ApplyDefaultOptionsWithoutSettingsDefault();
      dafnyOptions.UsingNewCli = true;

      if (dafnyOptions.Get(CommonOptionBag.WaitForDebugger)) {
        while (!Debugger.IsAttached) {
          Thread.Sleep(100);
        }
      }

      return await continuation(dafnyOptions, parseResult);
    }

    command.SetAction(Handle);
  }

  private static void ProcessOption(ParseResult parseResult, Option option, DafnyOptions dafnyOptions) {
    var options = dafnyOptions.Options;
    var result = parseResult.GetResult(option);
    object? projectFileValue = null;
    var hasProjectFileValue = dafnyOptions.DafnyProject?.TryGetValue(option, out projectFileValue) ?? false;
    object value;
    if (option.Arity.MaximumNumberOfValues <= 1) {
      // If multiple values aren't allowed, CLI options take precedence over project file options
      value = (result == null || result.Implicit) && hasProjectFileValue
        ? projectFileValue!
        : GetValueForOption(parseResult, option);
    } else {
      // If multiple values ARE allowed, CLI options come after project file options
      var elementType = option.ValueType.GetGenericArguments()[0];
      var valueAsList = (IList)Activator.CreateInstance(typeof(List<>).MakeGenericType(elementType))!;
      if (hasProjectFileValue) {
        foreach (var element in (IEnumerable)projectFileValue!) {
          valueAsList.Add(element);
        }
      }
      if (result != null) {
        foreach (var element in (IEnumerable)GetValueForOption(parseResult, option)) {
          valueAsList.Add(element);
        }
      }

      value = valueAsList;
    }

    options.OptionArguments[option] = value;
  }

  /// <summary>
  /// The invocation configuration also carries the input that commands read.
  /// </summary>
  private class DafnyInvocationConfiguration(TextReader input) : InvocationConfiguration {
    public TextReader Input { get; } = input;
  }

  public static Task<int> Execute(TextReader input, TextWriter output, TextWriter error, IReadOnlyList<string> arguments) {
    foreach (var option in AllOptions) {
      if (!option.Arity.Equals(ArgumentArity.ZeroOrMore) && !option.Arity.Equals(ArgumentArity.OneOrMore)) {
        option.AllowMultipleArgumentsPerToken = true;
      }
    }

    var configuration = new DafnyInvocationConfiguration(input) {
      Output = output,
      Error = error,
      // The commands do not observe cancellation, so Ctrl+C and SIGTERM end the process at once, not after a timeout.
      ProcessTerminationTimeout = null
    };
    return RootCommand.Parse(arguments).InvokeAsync(configuration);
  }

  private static readonly MethodInfo GetValueForOptionMethod = typeof(ParseResult).GetMethod(nameof(ParseResult.GetValue), 1,
    [typeof(Option<>).MakeGenericType(System.Type.MakeGenericMethodParameter(0))])!;

  // ParseResult.GetValue<T>(Option<T>) converts tokens to T, and there is no such method for an untyped Option,
  // so we use reflection to invoke the former, passing Option.ValueType as the T argument.
  // This technique could also be used to fix the discrepancy between
  // DafnyOptions.Get<T>(Option<T>) and DafnyOptions.Get(Option)
  // (where in that case the latter doesn't set the default value).
  private static object GetValueForOption(ParseResult result, Option option) {
    var generic = GetValueForOptionMethod.MakeGenericMethod(option.ValueType);
    return generic.Invoke(result, [option])!;
  }

  private static async Task<bool> ProcessFile(DafnyOptions dafnyOptions, FileInfo singleFile) {
    var isProjectFile = Path.GetExtension(singleFile.FullName) == DafnyProject.Extension;
    if (isProjectFile) {
      return await ProcessProjectFile(dafnyOptions, new Uri(singleFile.FullName));
    }

    dafnyOptions.CliRootSourceUris.Add(new Uri(singleFile.FullName));
    return true;
  }

  private static async Task<bool> ProcessProjectFile(DafnyOptions dafnyOptions, Uri file) {
    if (dafnyOptions.DafnyProject != null) {
      var first = dafnyOptions.GetPrintPath(dafnyOptions.DafnyProject.Uri.LocalPath);
      await dafnyOptions.ErrorWriter.WriteLineAsync($"Only one project file can be used at a time. Both {first} and {dafnyOptions.GetPrintPath(file.LocalPath)} were specified");
      return false;
    }

    if (!File.Exists(file.LocalPath)) {
      await dafnyOptions.ErrorWriter.WriteLineAsync($"Error: file {dafnyOptions.GetPrintPath(file.LocalPath)} not found");
      return false;
    }
    var projectFile = await DafnyProject.Open(OnDiskFileSystem.Instance, file, Token.Cli);

    await projectFile.Validate(dafnyOptions.OutputWriter, AllOptions);
    dafnyOptions.DafnyProject = projectFile;
    return true;
  }

  private static IEnumerable<Symbol> AllSymbols {
    get {
      var result = new HashSet<Symbol>();
      var commands = new Stack<Command>();
      commands.Push(RootCommand);
      while (commands.Any()) {
        var current = commands.Pop();
        result.Add(current);
        foreach (var option in current.Options) {
          result.Add(option);
        }
        foreach (var child in current.Subcommands) {
          commands.Push(child);
        }
      }
      return result;
    }
  }

  /// <summary>
  /// The options of all commands, except System.CommandLine's own help and version options.
  /// </summary>
  private static IEnumerable<Option> AllOptions =>
    AllSymbols.OfType<Option>().Where(option => option is not (HelpOption or VersionOption));

  private static void AddDeveloperHelp(RootCommand rootCommand) {
    var languageDeveloperHelp = new Option<bool>(ToolchainDebuggingHelpName) {
      Description = "Show help and usage information, including options designed for developing the Dafny language and toolchain.",
      Recursive = true,
      Action = new HelpIncludingHiddenSymbols(new HelpAction(), _ => true)
    };
    rootCommand.Add(languageDeveloperHelp);
    var help = rootCommand.Options.OfType<HelpOption>().Single();
    help.Action = new HelpIncludingHiddenSymbols((HelpAction)help.Action!, parseResult => parseResult.CommandResult.Command.Hidden);
  }

  /// <summary>
  /// Shows help, and includes the hidden commands and options when <c>showHidden</c> holds.
  /// </summary>
  private class HelpIncludingHiddenSymbols(HelpAction help, Func<ParseResult, bool> showHidden) : SynchronousCommandLineAction {
    public override bool ClearsParseErrors => true;

    public override int Invoke(ParseResult parseResult) {
      if (showHidden(parseResult)) {
        foreach (var symbol in AllSymbols) {
          symbol.Hidden = false;
        }
      }
      return help.Invoke(parseResult);
    }
  }

  private static async IAsyncEnumerable<DafnyFile> HandleDafnyProject(IFileSystem fileSystem, DafnyOptions options,
    ErrorReporter reporter,
    Uri uri,
    IOrigin uriOrigin,
    bool asLibrary) {
    if (!asLibrary) {
      reporter.Error(MessageSource.Project, uriOrigin, "Using a Dafny project file as a source file is not supported.");
      yield break;
    }

    var dependencyProject = await DafnyProject.Open(fileSystem, uri, uriOrigin);
    var dependencyOptions =
      DooFile.CheckAndGetLibraryOptions(reporter, uri, options, uriOrigin, dependencyProject.Options);
    if (dependencyOptions == null) {
      yield break;
    }

    if (options.Get(DafnyFile.DoNotVerifyDependencies) || !options.Verify) {
      foreach (var libraryRootSetFile in dependencyProject.GetRootSourceUris(fileSystem)) {
        var file = DafnyFile.HandleDafnyFile(fileSystem, reporter, dependencyOptions, libraryRootSetFile,
          dependencyProject.StartingToken, true, false);
        if (file != null) {
          yield return file;
        }
      }
    } else {
      if (options.Verbose) {
        await options.OutputWriter.Status($"Building dependency {options.GetPrintPath(uri.LocalPath)}");
      }

      dependencyOptions.Compile = true;
      dependencyOptions.RunAfterCompile = false;
      var libraryBackend = new LibraryBackend(dependencyOptions);
      dependencyOptions.Backend = libraryBackend;
      dependencyOptions.CompilerName = dependencyOptions.Backend.TargetId;

      dependencyOptions.DafnyProject = dependencyProject;
      dependencyOptions.CliRootSourceUris.Clear();
      dependencyOptions.Compile = true;
      dependencyOptions.RunAfterCompile = false;
      var exitCode = await SynchronousCliCompilation.Run(dependencyOptions);
      if (exitCode == 0 && libraryBackend.DooPath != null) {
        var dooUri = new Uri(libraryBackend.DooPath);
        await foreach (var dooResult in DafnyFile.HandleDooFile(fileSystem, reporter, options, dooUri, uriOrigin, true)) {
          yield return dooResult;
        }
      } else {
        reporter.Error(MessageSource.Project, uriOrigin, $"Failed to build dependency {options.GetPrintPath(uri.LocalPath)}");
      }
    }

  }
}