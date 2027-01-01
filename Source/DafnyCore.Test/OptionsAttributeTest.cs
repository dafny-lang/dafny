using Dafny;

namespace DafnyCore.Test;

public class OptionsAttributeTest {

  [Fact]
  public async Task AnOptionsAttributeTakesTheLastValueOfARepeatedOption() {
    var module = await ParseModule("""
      module {:options "--function-syntax:4", "--function-syntax:3",
                       "--quantifier-syntax:4", "--quantifier-syntax:3"} M { }
      """);
    Assert.Equal(FunctionSyntaxOptions.Version3, module.Options.FunctionSyntax);
    Assert.Equal(QuantifierSyntaxOptions.Version3, module.Options.QuantifierSyntax);
  }

  [Fact]
  public async Task AnOptionsAttributeKeepsTheValuesOfTheOptionsItDoesNotSet() {
    var options = DafnyOptions.Default;
    options.Set(CommonOptionBag.QuantifierSyntax, QuantifierSyntaxOptions.Version3);
    options.ApplyBinding(CommonOptionBag.QuantifierSyntax);
    var module = await ParseModule("""module {:options "--function-syntax:3"} M { }""", options);
    Assert.Equal(FunctionSyntaxOptions.Version3, module.Options.FunctionSyntax);
    Assert.Equal(QuantifierSyntaxOptions.Version3, module.Options.QuantifierSyntax);
  }

  [Fact]
  public async Task AnOptionsAttributeKeepsTheValuesThatAnEarlierOneSets() {
    var module = await ParseModule("""module {:options "--function-syntax:3"} {:options "--quantifier-syntax:3"} M { }""");
    Assert.Equal(FunctionSyntaxOptions.Version3, module.Options.FunctionSyntax);
    Assert.Equal(QuantifierSyntaxOptions.Version3, module.Options.QuantifierSyntax);
  }

  [Theory]
  [InlineData("-functionSyntax:3", "-quantifierSyntax 3")]
  [InlineData("/functionSyntax:3", "--quantifier-syntax:3")]
  public async Task AnOptionsAttributeAcceptsTheLegacyNamesOfItsOptions(string functionSyntax, string quantifierSyntax) {
    var module = await ParseModule($$"""module {:options "{{functionSyntax}}", "{{quantifierSyntax}}"} M { }""");
    Assert.Equal(FunctionSyntaxOptions.Version3, module.Options.FunctionSyntax);
    Assert.Equal(QuantifierSyntaxOptions.Version3, module.Options.QuantifierSyntax);
  }

  [Theory]
  [InlineData("-zzz:1", "Option -zzz:1 unrecognized or unsupported in ':options' attributes.")]
  // On a command line, @zzz names a response file.
  [InlineData("@zzz", "Option @zzz unrecognized or unsupported in ':options' attributes.")]
  [InlineData("--quantifier-syntax:5", "Argument '5' not recognized.")]
  [InlineData("--help", "Option --help unrecognized or unsupported in ':options' attributes.")]
  [InlineData("[--quantifier-syntax:3]", "Option [--quantifier-syntax:3] unrecognized or unsupported in ':options' attributes.")]
  // A directive before an option that the attribute would otherwise set.
  [InlineData("[suggest] --quantifier-syntax:3", "Option [suggest] unrecognized or unsupported in ':options' attributes.")]
  [InlineData("options --quantifier-syntax:3", "Option options unrecognized or unsupported in ':options' attributes.")]
  public async Task AnOptionsAttributeReportsAnArgumentThatItDoesNotAccept(string argument, string message) {
    var reporter = new BatchErrorReporter(DafnyOptions.Default);
    var parse = await ProgramParser.Parse($$"""module {:options "{{argument}}"} M { }""", new Uri("untitled:error"), reporter);
    Assert.StartsWith(message, Assert.Single(reporter.AllMessages).Message);
    // The attribute sets no option.
    var module = parse.Program.DefaultModuleDef.TopLevelDecls.OfType<LiteralModuleDecl>().Single();
    Assert.Equal(QuantifierSyntaxOptions.Version4, module.Options.QuantifierSyntax);
  }

  private static async Task<LiteralModuleDecl> ParseModule(string program, DafnyOptions? options = null) {
    var reporter = new BatchErrorReporter(options ?? DafnyOptions.Default);
    var parse = await ProgramParser.Parse(program, new Uri("untitled:options"), reporter);
    Assert.True(reporter.ErrorCount == 0, string.Join("\n", reporter.AllMessages.Select(message => message.Message)));
    return parse.Program.DefaultModuleDef.TopLevelDecls.OfType<LiteralModuleDecl>().Single();
  }
}
