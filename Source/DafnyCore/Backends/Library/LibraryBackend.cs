#nullable disable
using System;
using System.Collections.Generic;
using System.Collections.ObjectModel;
using System.IO;
using System.IO.Compression;
using System.Linq;
using System.Threading.Tasks;
using DafnyCore;

namespace Microsoft.Dafny.Compilers;

public class LibraryBackend : ExecutableBackend {
  public LibraryBackend(DafnyOptions options) : base(options) {
  }

  public override IReadOnlySet<string> SupportedExtensions => new HashSet<string> { };

  public override string TargetName => "Dafny Library (.doo)";

  /// Some tests still fail when using the lib back-end, for example due to disallowed assumptions being present in the test,
  /// such as empty constructors with ensures clauses, generated from iterators
  public override bool IsStable => false;

  public override string TargetExtension => "doo";
  public override string TargetId => "lib";

  public override string TargetBaseDir(string dafnyProgramName) =>
    $"{Path.GetFileNameWithoutExtension(dafnyProgramName)}-lib";

  public override bool TextualTargetIsExecutable => false;

  public override bool SupportsInMemoryCompilation => false;

  public override IReadOnlySet<Feature> UnsupportedFeatures => new HashSet<Feature> {
    Feature.LegacyCLI,
    Feature.RuntimeCoverageReport
  };

  // Necessary since Compiler is null
  public override string ModuleSeparator => ".";

  public string DooPath { get; set; }

  private IReadOnlyList<Uri> copiedDooFiles = [];

  protected override SinglePassCodeGenerator CreateCodeGenerator() {
    return null;
  }

  public override Task<bool> OnPostGenerate(string dafnyProgramName, string targetFilename, IDafnyOutputWriter outputWriter) {
    // Not calling base.OnPostCompile() since it references `compiler`
    return Task.FromResult(true);
  }

  public override string PublicIdProtect(string name) {
    throw new NotSupportedException();
  }

  public override void Compile(Program dafnyProgram, string dafnyProgramName, ConcreteSyntaxTree output) {
    if (!Options.UsingNewCli) {
      throw new UnsupportedFeatureException(dafnyProgram.GetStartOfFirstFileToken(), Feature.LegacyCLI);
    }

    var compilation = dafnyProgram.Compilation;
    var dooPath = DooFilePath(dafnyProgramName);
    copiedDooFiles = compilation.RootSourceUris.Where(uri =>
      uri.LocalPath.EndsWith(DooFile.Extension, StringComparison.OrdinalIgnoreCase) &&
      !compilation.AlreadyCompiledRoots.Contains(uri) &&
      !string.Equals(uri.LocalPath, dooPath, DafnyProject.FileSystemCaseComparison)).ToList();

    var dooFile = new DooFile(dafnyProgram.AfterParsingClone);
    dooFile.Write(output);
  }

  public override void EmitCallToMain(Method mainMethod, string baseName, ConcreteSyntaxTree callToMainTree) {
    // No-op
  }

  private string DooFilePath(string dafnyProgramName) {
    return Path.GetFullPath(Path.ChangeExtension(dafnyProgramName, DooFile.Extension));
  }

  public override async Task<(bool Success, object CompilationResult)> CompileTargetProgram(string dafnyProgramName,
    string targetProgramText, string callToMain,
    string targetFilename,
    ReadOnlyCollection<string> otherFileNames, bool runAfterCompile, IDafnyOutputWriter outputWriter) {

    var targetDirectory = Path.GetFullPath(Path.GetDirectoryName(targetFilename));
    DooPath = DooFilePath(dafnyProgramName);
    var printedDooPath = TokenExtensions.GetRelativeFilename(Options, DooPath);

    File.Delete(DooPath);

    try {
      ZipFile.CreateFromDirectory(targetDirectory, DooPath);
    } catch (IOException) {
      if (File.Exists(DooPath)) {
        await outputWriter.Status($"Failed to delete doo file at {printedDooPath}");
      }

      throw;
    }
    if (Options.Verbose) {
      await outputWriter.Status($"Wrote Dafny library to {printedDooPath}");
    }
    // Not a diagnostic: an info is hidden without --show-hints, and a warning fails the build unless --allow-warnings is
    // given, which the library then requires of its users.
    foreach (var copied in copiedDooFiles) {
      await outputWriter.Status($"Note: {TokenExtensions.GetRelativeFilename(Options, copied.LocalPath)} was passed as a " +
                                $"source file, so its contents are copied into {printedDooPath}, and a program cannot use both. " +
                                "Pass it with --library to depend on it instead.");
    }

    return (true, null);
  }

  public override Task<bool> RunTargetProgram(string dafnyProgramName, string targetProgramText, string callToMain,
    string targetFilename,
    ReadOnlyCollection<string> otherFileNames, object compilationResult,
    IDafnyOutputWriter outputWriter) {
    var dooPath = DooFilePath(dafnyProgramName);
    return RunTargetDafnyProgram(dooPath, outputWriter, true);
  }
}