using Microsoft.Dafny;

namespace DafnyDriver.Test;

public class HelpTest {
  [Fact]
  public async Task HelpThatShowsHiddenSymbolsLeavesThemHidden() {
    var legacyHelp = await Run("/help");
    var help = await Run("--help");

    Assert.NotEqual(help, await Run("--help-internal"));
    await Run("extract", "--help");

    // Check the legacy help first: it changes no symbol, so it sees what the helps above left behind.
    Assert.Equal(legacyHelp, await Run("/help"));
    Assert.Equal(help, await Run("--help"));
  }

  [Fact]
  public async Task HelpPrintsOneAtATime() {
    var help = await Run("--help");
    var internalHelp = await Run("--help-internal");

    // Many concurrent helps, so that without the lock at least one of them prints the wrong help.
    var helps = await Task.WhenAll(Enumerable.Range(0, 256).Select(i => Run(i % 2 == 0 ? "--help" : "--help-internal")));
    Assert.All(helps, (output, i) => Assert.Equal(i % 2 == 0 ? help : internalHelp, output));
  }

  private static async Task<string> Run(params string[] arguments) {
    var output = new StringWriter();
    await DafnyBackwardsCompatibleCli.MainWithWriters(output, output, TextReader.Null, arguments);
    return output.ToString();
  }
}
