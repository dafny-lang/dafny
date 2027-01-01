using System;
using System.CommandLine;
using System.Threading.Tasks;
using DafnyDriver.Commands;

namespace Dafny;

static class ResolveCommand {

  public static readonly Option<DafnyOptions.IncludesModes> PrintIncludes = new("--print-includes") {
    Description = "Print the files that the input files include, directly (Immediate) or transitively (Transitive), " +
                  "instead of resolving the program, which is parsed only.",
    Hidden = true
  };

  static ResolveCommand() {
    DafnyOptions.RegisterLegacyBinding(PrintIncludes, (options, value) => options.PrintIncludesMode = value);
    OptionRegistry.RegisterOption(PrintIncludes, OptionScope.Cli);
  }

  public static Command Create() {
    var result = new Command("resolve", "Only check for parse and type resolution errors.");
    result.Add(DafnyCommands.FilesArgument);
    result.Add(PrintIncludes);
    foreach (var option in DafnyCommands.ConsoleOutputOptions.Concat(DafnyCommands.ResolverOptions)) {
      result.Add(option);
    }
    DafnyNewCli.SetHandlerUsingDafnyOptionsContinuation(result, (options, _) => {
      if (options.PrintIncludesMode != DafnyOptions.IncludesModes.None) {
        return PrintIncludedFiles(options);
      }
      options.ResolveOnlyUsedLibraryModules = true;
      return HandleWithoutSolver(options, compilation => compilation.Resolution);
    });
    return result;
  }

  /// <summary>
  /// Parses the program, which prints the files that it includes, without resolving it.
  /// </summary>
  private static async Task<int> PrintIncludedFiles(DafnyOptions options) {
    options.Set(DafnyFile.DoNotVerifyDependencies, true);
    var (exitValue, dafnyFiles, _) = await SynchronousCliCompilation.GetDafnyFiles(options);
    if (exitValue != ExitValue.SUCCESS) {
      return (int)exitValue;
    }
    var dafnyFileNames = DafnyFile.FileNames(dafnyFiles);
    var programName = dafnyFileNames.Count == 1 ? dafnyFileNames[0] : "the_program";
    var (_, error) = await DafnyMain.Parse(dafnyFiles, programName, options);
    if (error != null) {
      await options.OutputWriter.Status(error);
      return (int)ExitValue.DAFNY_ERROR;
    }
    return (int)ExitValue.SUCCESS;
  }

  public static async Task<int> HandleWithoutSolver(DafnyOptions options, Func<CliCompilation, Task> process) {
    options.Set(DafnyFile.DoNotVerifyDependencies, true);
    using var compilation = CliCompilation.Create(options);
    compilation.Compilation.ShouldProcessSolverOptions = false;
    compilation.Start();
    await process(compilation);

    var value = await compilation.GetAndReportExitValue();
    if (value == ExitValue.SUCCESS) {
      await options.OutputWriter.Status("\nDafny program verifier did not attempt verification");
    }
    return (int)value;
  }
}