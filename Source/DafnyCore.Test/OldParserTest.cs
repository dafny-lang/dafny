using Microsoft.Boogie;
using Dafny;

namespace DafnyCore.Test;

public class OldParserTest {

  [Fact]
  public void CreateUsingOldParserRejectsArgumentsItCannotParse() {
    Assert.Throws<ArgumentException>(() => DafnyOptions.CreateUsingOldParser(TextWriter.Null, null, "-noSuchOption"));
  }

  public static TheoryData<string> MalformedArguments => new() {
    "", // ArgumentException
    "/enableUnSatCoreExtraction:x", // FormatException
    "/enableUnSatCoreExtraction:99999999999", // OverflowException
    "/printModelToFile:/no-such-directory/model", // IOException
    "/proverDll:" + Path.ChangeExtension(typeof(OldParserTest).Assembly.Location, ".deps.json"), // BadImageFormatException
  };

  [Theory]
  [MemberData(nameof(MalformedArguments))]
  public void ParseReportsMalformedArguments(string argument) {
    var errors = new StringWriter();
    Assert.False(new DafnyOptions(TextReader.Null, TextWriter.Null, errors).Parse([argument]));
    Assert.StartsWith("Invalid argument: ", errors.ToString());
  }

  [Fact]
  public void BoogieArgumentsGetBoogiesDefaults() {
    var options = new DafnyOptions(TextReader.Null, TextWriter.Null, TextWriter.Null);
    Assert.True(options.ParseBoogieArguments(["/proverLog:p@PREFIX@.smt2"]));
    // Boogie's defaults expand @PREFIX@.
    Assert.Equal("p.smt2", options.ProverLogFilePath);
  }

  [Fact]
  public void ParseLetsBugsPropagate() {
    Assert.Throws<ArgumentNullException>(() => new BuggyOptions().Parse(["a.dfy"]));
  }

  private class BuggyOptions() : DafnyOptions(TextReader.Null, TextWriter.Null, TextWriter.Null) {
    protected override void AddFile(string file, CommandLineParseState ps) => throw new ArgumentNullException();
  }
}
