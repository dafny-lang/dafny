using System;
using Xunit;
using XUnitExtensions.Lit;

namespace IntegrationTests;

public class OutputCheckCommandTest {
  [Fact]
  public void ParseRequiresBothFiles() {
    var config = new LitTestConfiguration(new(), new(), [], []);
    Assert.Equal(new OutputCheckCommand("output.txt", "test.dfy"),
      OutputCheckCommand.Parse(["--file-to-check", "output.txt", "test.dfy"], config));
    Assert.Throws<ArgumentException>(() => OutputCheckCommand.Parse(["--file-to-check", "output.txt"], config));
    Assert.Throws<ArgumentException>(() => OutputCheckCommand.Parse(["test.dfy"], config));
  }
}
