using System.Runtime.CompilerServices;
using Microsoft.Dafny;

namespace DafnyCore.Test;

public class QuantifiedVarTest {
  /// The domain of `w` declares `y` and its range declares `x`; the parser clones both when it extracts the range.
  [Fact]
  public async Task ParsingADomainAndRangeKeepsNoTokenAlive() {
    var token = await ParseAndGetAToken(
      "function F(s: set<int>): set<int> { set w <- (set y | y in s) | exists x :: x in s && w == x }");
    GC.Collect();
    GC.WaitForPendingFinalizers();
    GC.Collect();
    Assert.False(token.IsAlive);
  }

  [MethodImpl(MethodImplOptions.NoInlining)]
  private static async Task<WeakReference> ParseAndGetAToken(string source) {
    var reporter = new BatchErrorReporter(DafnyOptions.CreateUsingOldParser(TextWriter.Null));
    var parse = await ProgramParser.Parse(source, new Uri("untitled:range.dfy"), reporter);
    Assert.Equal(0, reporter.ErrorCount);
    return new WeakReference(parse.Program.DefaultModuleDef.DefaultClass!.Members.Single().StartToken);
  }
}
