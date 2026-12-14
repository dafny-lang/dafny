using Microsoft.Dafny;

namespace DafnyCore.Test;

public class OptionsAttributeTest {

  /// <summary>
  /// DafnyCore's tests run no command line, so this also checks that none has to run first.
  /// </summary>
  [Fact]
  public async Task AnOptionsAttributeTakesTheLastValueOfARepeatedOption() {
    const string program = """
      module {:options "--function-syntax:4", "--function-syntax:3",
                       "--quantifier-syntax:4", "--quantifier-syntax:3"} M { }
      """;
    var options = DafnyOptions.CreateUsingOldParser(TextWriter.Null);
    var reporter = new BatchErrorReporter(options);
    var parse = await ProgramParser.Parse(program, new Uri("untitled:repeated"), reporter);
    Assert.True(reporter.ErrorCount == 0, string.Join("\n", reporter.AllMessages.Select(message => message.Message)));
    var module = parse.Program.DefaultModuleDef.TopLevelDecls.OfType<LiteralModuleDecl>().Single();
    Assert.Equal(FunctionSyntaxOptions.Version3, module.Options.FunctionSyntax);
    Assert.Equal(QuantifierSyntaxOptions.Version3, module.Options.QuantifierSyntax);
  }
}
