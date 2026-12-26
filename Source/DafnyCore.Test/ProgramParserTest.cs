using Microsoft.Dafny;

namespace DafnyCore.Test;

public class ProgramParserTest {
  [Fact]
  public async Task SelfSynonymsMoveWithTheirDeclarationsIntoTheDefaultModule() {
    var reporter = new BatchErrorReporter(DafnyOptions.CreateUsingOldParser(TextWriter.Null));
    var parse = await ProgramParser.Parse("class C {}", new Uri("untitled:self.dfy"), reporter);
    Assert.Equal(0, reporter.ErrorCount);
    var module = parse.Program.DefaultModuleDef;
    var c = module.SourceDecls.OfType<ClassDecl>().Single();
    Assert.Same(module, c.SelfSynonymDecl().ContainingModule);
    Assert.Same(module, c.NonNullTypeDecl!.SelfSynonymDecl().ContainingModule);
  }
}
