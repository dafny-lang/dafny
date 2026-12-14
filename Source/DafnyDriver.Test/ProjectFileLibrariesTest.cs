using DafnyDriver.Commands;
using Microsoft.Dafny;

namespace DafnyDriver.Test;

/// <summary>
/// Reading a project file given as a library must not depend on which classes the process used before, so each test
/// loads its own copy of Dafny, in which nothing has been used yet.
/// </summary>
public class ProjectFileLibrariesTest {

  [Theory]
  [InlineData(nameof(SynchronousCliCompilation))]
  [InlineData(nameof(CliCompilation))]
  public async Task ACompilationReadsAProjectFileLibraryWithoutTheCommandLine(string compilation) {
    var directory = Directory.CreateTempSubdirectory().FullName;
    try {
      var library = await WriteLibrary(directory);
      var program = Path.Combine(directory, "Program.dfy");
      await File.WriteAllTextAsync(program, "module Program { import Library const x := Library.F() }");

      var dafny = new FreshDafny();
      var output = new StringWriter();
      var options = dafny.Call(typeof(DafnyOptions), nameof(DafnyOptions.CreateUsingOldParser), output, null,
        new[] { "/compile:0", "/noVerify", $"/library:{library}", program });
      int exitCode;
      if (compilation == nameof(SynchronousCliCompilation)) {
        exitCode = await (Task<int>)dafny.Call(typeof(SynchronousCliCompilation), nameof(SynchronousCliCompilation.Run), options)!;
      } else {
        dynamic cliCompilation = dafny.Call(typeof(CliCompilation), nameof(CliCompilation.Create), options)!;
        cliCompilation.Compilation.ShouldProcessSolverOptions = false;
        cliCompilation.Start();
        await cliCompilation.Resolution;
        exitCode = await cliCompilation.GetAndReportExitCode();
      }
      Assert.True(exitCode == 0, output.ToString());
    }
    finally {
      Directory.Delete(directory, true);
    }
  }

  /// <summary>
  /// The language server that <c>dafny server</c> starts reads libraries like this, without CliCompilation or
  /// SynchronousCliCompilation.
  /// </summary>
  [Fact]
  public async Task AfterTheCommandLineIsBuiltAProjectFileLibraryCanBeRead() {
    var directory = Directory.CreateTempSubdirectory().FullName;
    try {
      var library = await WriteLibrary(directory);

      var dafny = new FreshDafny();
      dafny.Copy(typeof(DafnyNewCli)).GetField(nameof(DafnyNewCli.RootCommand))!.GetValue(null);
      var options = dafny.Call(typeof(DafnyOptions), nameof(DafnyOptions.CreateUsingOldParser), TextWriter.Null, null,
        new[] { "/noVerify" });
      var reporter = Activator.CreateInstance(dafny.Copy(typeof(BatchErrorReporter)), options);
      var fileSystem = dafny.Copy(typeof(OnDiskFileSystem)).GetField(nameof(OnDiskFileSystem.Instance))!.GetValue(null);
      var files = (IAsyncEnumerable<object>)dafny.Call(typeof(DafnyFile), nameof(DafnyFile.CreateAndValidate),
        fileSystem, reporter, options, new Uri(library), null, true, null)!;
      await using var enumerator = files.GetAsyncEnumerator();
      Assert.True(await enumerator.MoveNextAsync());
    }
    finally {
      Directory.Delete(directory, true);
    }
  }

  private static async Task<string> WriteLibrary(string directory) {
    var library = Path.Combine(directory, "library");
    Directory.CreateDirectory(library);
    await File.WriteAllTextAsync(Path.Combine(library, "Library.dfy"), "module Library { function F(): int { 1 } }");
    var projectFile = Path.Combine(library, DafnyProject.FileName);
    await File.WriteAllTextAsync(projectFile, "includes = [\"Library.dfy\"]");
    return projectFile;
  }
}
