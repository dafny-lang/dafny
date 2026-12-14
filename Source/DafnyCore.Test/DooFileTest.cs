using Microsoft.Dafny;
using Microsoft.Extensions.Logging;
using Microsoft.Extensions.Logging.Abstractions;
using Tomlyn;

namespace DafnyCore.Test;

public class DooFileTest {
  [Fact]
  public async Task RoundTripCurrentVersion() {
    var options = DafnyOptions.Default;
    options.ApplyDefaultOptionsWithoutSettingsDefault();
    var program = await ParseProgram("module MyModule { function TheAnswer(): int { 42 } }", options);
    options.ProcessSolverOptions(program.Reporter, Token.Cli);
    var dooFile = new DooFile(program);

    var path = Path.GetTempFileName();
    dooFile.Write(path);
    var loadedDooFile = await DooFile.Read(path);

    Assert.Equal(DooFile.ManifestData.CurrentDooFileVersion, loadedDooFile.Manifest.DooFileVersion);
    Assert.Equal(options.VersionNumber, loadedDooFile.Manifest.DafnyVersion);
    Assert.Equal(options.SolverIdentifier, loadedDooFile.Manifest.SolverIdentifier);
    Assert.Equal(options.SolverVersion.ToString(), loadedDooFile.Manifest.SolverVersion);
  }

  [Fact]
  public void UnknownManifestEntries() {
    var filePath = Path.Combine(Directory.GetCurrentDirectory(), "TestFiles/DooFileTest/badManifest.toml");
    var source = File.ReadAllText(filePath);
    Assert.Throws<TomlException>(() => DooFile.ManifestData.Read(new StringReader(source)));
  }

  [Fact]
  public void ManifestLeavesOutAnEmptyList() {
    var options = DafnyOptions.CreateUsingOldParser(TextWriter.Null);
    options.Set(BoogieOptionBag.BoogieArguments, new List<string>());
    Assert.DoesNotContain("boogie", new DooFile.ManifestData(options).Options.Keys);
    options.Set(BoogieOptionBag.BoogieArguments, new List<string> { "/vcsCores:2" }.Where(_ => false));
    Assert.DoesNotContain("boogie", new DooFile.ManifestData(options).Options.Keys);
    options.Set(BoogieOptionBag.BoogieArguments, new List<string> { "/vcsCores:2" });
    Assert.Contains("boogie", new DooFile.ManifestData(options).Options.Keys);
  }

  private static async Task<Program> ParseProgram(string dafnyProgramText, DafnyOptions options) {
    const string fullFilePath = "untitled:foo";
    var rootUri = new Uri(fullFilePath);
    Microsoft.Dafny.Type.ResetScopes();
    var errorReporter = new ConsoleErrorReporter(options);
    var parseResult = await ProgramParser.Parse(dafnyProgramText, rootUri, errorReporter);
    Assert.Equal(0, errorReporter.ErrorCount);
    return parseResult.Program;
  }
}
