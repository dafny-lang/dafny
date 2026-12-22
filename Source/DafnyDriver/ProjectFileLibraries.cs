using System;
using System.Collections.Generic;
using System.IO;
using DafnyCore;

namespace Microsoft.Dafny;

/// <summary>
/// Lets Dafny read a project file given as a library. Calling Ensure runs the static constructor, which registers the
/// handler. Building the command line calls Ensure, and so must DafnyDriver code that reads files without it.
/// A process without DafnyDriver, such as one that embeds the language server, cannot read such a library.
/// </summary>
static class ProjectFileLibraries {

  static ProjectFileLibraries() {
    DafnyFile.RegisterExtensionHandler(DafnyProject.Extension, HandleDafnyProject);
  }

  public static void Ensure() {
  }

  private static async IAsyncEnumerable<DafnyFile> HandleDafnyProject(DafnyOptions options, IFileSystem fileSystem,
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

    if (!options.Get(DafnyFile.DoNotVerifyDependencies) && options.Verify) {
      if (options.Verbose) {
        await options.OutputWriter.Status($"Verifying dependency {options.GetPrintPath(uri.LocalPath)}");
      }

      var verificationOptions = new DafnyOptions(dependencyOptions) {
        DafnyProject = dependencyProject,
        CliRootSourceUris = [],
        UseStdin = false,
        CompilerName = null,
        Compile = false,
        ForceCompile = false,
        SpillTargetCode = 0
      };
      if (await SynchronousCliCompilation.Run(verificationOptions) != 0) {
        reporter.Error(MessageSource.Project, uriOrigin, $"Failed to verify dependency {options.GetPrintPath(uri.LocalPath)}");
        yield break;
      }
    }

    foreach (var libraryRootSetFile in dependencyProject.GetRootSourceUris(fileSystem)) {
      if (Path.GetExtension(libraryRootSetFile.LocalPath).ToLower() == DooFile.Extension) {
        await foreach (var dooFile in DafnyFile.HandleDooFile(fileSystem, reporter, dependencyOptions, libraryRootSetFile,
                         dependencyProject.StartingToken, true)) {
          yield return dooFile;
        }
      } else if (DafnyFile.HandleDafnyFile(fileSystem, reporter, dependencyOptions, libraryRootSetFile,
                   dependencyProject.StartingToken, true, false) is { } file) {
        yield return file;
      }
    }
  }
}
