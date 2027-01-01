using Dafny;

namespace DafnyDriver.Test;

public class HelpTest {
  [Fact]
  public async Task HelpThatShowsHiddenSymbolsLeavesThemHidden() {
    var help = await Run("--help");

    Assert.NotEqual(help, await Run("--help-internal"));
    await Run("extract", "--help");

    Assert.Equal(help, await Run("--help"));
  }

  [Fact]
  public async Task HelpPrintsOneAtATime() {
    string[] helpOptions = ["--help", "--help-internal"];
    var helps = new List<string>();
    foreach (var helpOption in helpOptions) {
      helps.Add(await Run(helpOption));
    }

    // Many concurrent helps, so that without the lock at least one of them prints the wrong help.
    var outputs = await Task.WhenAll(Enumerable.Range(0, 384).Select(i => Run(helpOptions[i % helpOptions.Length])));
    Assert.All(outputs, (output, i) => Assert.Equal(helps[i % helpOptions.Length], output));
  }

  [Theory]
  [InlineData("--solver-option-help")]
  [InlineData("--boogie", "-proverHelp")]
  public async Task SolverOptionHelpPrintsTheSolverOptions(params string[] help) {
    var output = new StringWriter();
    var exitCode = await DafnyNewCli.Execute(TextReader.Null, output, output, ["verify", .. help]);
    Assert.True(exitCode == 0, output.ToString());
    Assert.Contains("SMT-specific options:", output.ToString());
  }

  [Theory]
  [InlineData("--boogie-help")]
  [InlineData("--boogie", "/help")]
  public async Task BoogieHelpPrintsBoogiesOptions(params string[] help) {
    var output = new StringWriter();
    var exitCode = await DafnyNewCli.Execute(TextReader.Null, output, output, ["verify", .. help]);
    Assert.True(exitCode == 0, output.ToString());
    Assert.StartsWith("The options of Boogie, which --boogie passes to it:", output.ToString());
    Assert.Contains("/proverOpt:", output.ToString());
  }

  private static async Task<string> Run(params string[] arguments) {
    var output = new StringWriter();
    await DafnyBackwardsCompatibleCli.MainWithWriters(output, output, TextReader.Null, arguments);
    return output.ToString();
  }
}
