using System.CommandLine;
using Microsoft.Dafny;

namespace DafnyCore.Test;

public class CommandLineOptionExtensionsTest {
  [Fact]
  public void ParseAloneReusesItsRootCommand() {
    var option = new Option<int>("--option");
    Assert.Equal(1, option.ParseAlone(["--option", "1"]).GetValue(option));
    Assert.Equal(2, option.ParseAlone(["--option", "2"]).GetValue(option));
    Assert.Single(option.Parents);
  }
}
