using System.Collections.Concurrent;
using Dafny;

namespace DafnyCore.Test;

public class VisibilityScopeTest {
  /// Scopes created by several threads at once must all be distinct.
  [Fact]
  public void ConcurrentlyCreatedScopesAreDistinct() {
    const int threadCount = 8;
    const int scopesPerThread = 10_000;
    using var start = new Barrier(threadCount);
    var created = new ConcurrentBag<List<VisibilityScope>>();
    var threads = Enumerable.Range(0, threadCount).Select(_ => new Thread(() => {
      start.SignalAndWait();
      var scopes = new List<VisibilityScope>(scopesPerThread);
      for (var i = 0; i < scopesPerThread; i++) {
        scopes.Add(new VisibilityScope("s"));
      }
      created.Add(scopes);
    })).ToList();
    threads.ForEach(thread => thread.Start());
    threads.ForEach(thread => thread.Join());

    // A scope that sees the union of the scopes before it shares a token with one of them.
    var union = new VisibilityScope();
    var overlapping = 0;
    foreach (var scope in created.SelectMany(scopes => scopes)) {
      if (scope.VisibleInScope(union)) {
        overlapping++;
      }
      union.Augment(scope);
    }
    Assert.Equal(0, overlapping);
  }

  /// One program has an error in the module dependency graph, the other in a module.
  [Theory]
  [InlineData("module A { import Unknown }")]
  [InlineData("method M() { var x: int := true; }")]
  public async Task ResolutionWithErrorsDisablesScopes(string source) {
    var (program, reporter) = await Parse(source);
    ResolveOnThisThread(program);
    Assert.NotEqual(0, reporter.ErrorCount);
    AssertScopesDisabled();
  }

  [Fact]
  public async Task CancelledResolutionDisablesScopes() {
    var (program, _) = await Parse("method M() { }");
    var resolver = new ProgramResolver(program);
    Assert.Throws<OperationCanceledException>(() => { _ = resolver.Resolve(new CancellationToken(true)); });
    AssertScopesDisabled();
  }

  /// Translation reports the assertion to a reporter that throws.
  [Fact]
  public async Task TranslationThatThrowsDisablesScopes() {
    var (program, reporter) = await Parse("method M() { assert true; }");
    ResolveOnThisThread(program);
    Assert.Equal(0, reporter.ErrorCount);
    program.Options.Set(CommonOptionBag.ShowAssertions, CommonOptionBag.AssertionShowMode.All);
    var generator = new BoogieGenerator(new ThrowingReporter(program.Options), program.ProofDependencyManager);
    Assert.Throws<OperationCanceledException>(() => generator.DoTranslation(program, program.DefaultModuleDef));
    AssertScopesDisabled();
  }

  [Fact]
  public async Task ModulesPopsItsScopeWhenTheCallerStopsEarly() {
    var (program, reporter) = await Parse("module A { }");
    ResolveOnThisThread(program);
    Assert.Equal(0, reporter.ErrorCount);
    using var scopes = Dafny.Type.EnableScopes();
    _ = program.Modules().First();
    Assert.Null(Dafny.Type.GetScope());
  }

  private static async Task<(Dafny.Program Program, ErrorReporter Reporter)> Parse(string source) {
    var reporter = new BatchErrorReporter(DafnyOptions.CreateUsingOldParser(TextWriter.Null));
    var parse = await ProgramParser.Parse(source, new Uri("untitled:scopes.dfy"), reporter);
    Assert.Equal(0, reporter.ErrorCount);
    return (parse.Program, reporter);
  }

  private static void AssertScopesDisabled() {
    Dafny.Type.PushScope(new VisibilityScope());
    var visible = Dafny.Type.GetScope();
    Dafny.Type.ResetScopes();
    Assert.Null(visible);
  }

  /// The scopes belong to a thread, so resolution has to run on the one that checks them.
  private static void ResolveOnThisThread(Dafny.Program program) {
    Assert.True(new ProgramResolver(program).Resolve(CancellationToken.None).IsCompletedSuccessfully);
  }

  private class ThrowingReporter(DafnyOptions options) : BatchErrorReporter(options) {
    public override bool MessageCore(DafnyDiagnostic dafnyDiagnostic) => throw new OperationCanceledException();
  }
}
