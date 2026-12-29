using System;
using System.CommandLine;
using System.Threading.Tasks;
using DafnyDriver.Commands;

namespace Microsoft.Dafny;

static class ResolveCommand {

  public static Command Create() {
    var result = new Command("resolve", "Only check for parse and type resolution errors.");
    result.Add(DafnyCommands.FilesArgument);
    foreach (var option in DafnyCommands.ConsoleOutputOptions.Concat(DafnyCommands.ResolverOptions)) {
      result.Add(option);
    }
    DafnyNewCli.SetHandlerUsingDafnyOptionsContinuation(result, (options, _) => {
      options.ResolveOnlyUsedLibraryModules = true;
      return HandleWithoutSolver(options, compilation => compilation.Resolution);
    });
    return result;
  }

  public static async Task<int> HandleWithoutSolver(DafnyOptions options, Func<CliCompilation, Task> process) {
    options.Set(DafnyFile.DoNotVerifyDependencies, true);
    var compilation = CliCompilation.Create(options);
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