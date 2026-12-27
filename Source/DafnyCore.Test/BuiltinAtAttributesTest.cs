using Microsoft.Dafny;

namespace DafnyCore.Test;

public class BuiltinAtAttributesTest {
  /// `@Compile` without an argument stands for `@Compile(true)`, with the default `true` from the table of built-in
  /// attributes.
  [Fact]
  public async Task ResolutionLeavesTheTableUnresolved() {
    var options = DafnyOptions.CreateUsingOldParser(TextWriter.Null);
    var reporter = new BatchErrorReporter(options);
    var parse = await ProgramParser.Parse("@Compile method M() { }", new Uri("untitled:compile.dfy"), reporter);
    await new ProgramResolver(parse.Program).Resolve(CancellationToken.None);
    Assert.Equal(0, reporter.ErrorCount);
    var compile = Attributes.BuiltinAtAttributes.Single(attribute => attribute.Name == "Compile");
    Assert.Null(compile.Args.Single().DefaultValue!.PreType);
  }
}
