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

  /// A resolution that reports errors, in the module dependency graph or in a module, leaves the visibility scopes of
  /// its thread disabled, since the thread's later work can be on another program, which would then see the scopes
  /// that this work pushes.
  [Theory]
  [InlineData("module A { import Unknown }")]
  [InlineData("method M() { var x: int := true; }")]
  public async Task ResolutionWithErrorsDisablesScopes(string source) {
    var (program, reporter) = await Parse(source);
    ResolveOnThisThread(program);
    Assert.NotEqual(0, reporter.ErrorCount);
    Dafny.Type.PushScope(new VisibilityScope());
    var visible = Dafny.Type.GetScope();
    Dafny.Type.PopScope();
    Assert.Null(visible);
  }

  /// Modules() pops the scope it pushes for a module also when its caller stops early, as HasMain does.
  [Fact]
  public async Task ModulesPopsItsScopeWhenTheCallerStopsEarly() {
    var (program, reporter) = await Parse("module A { } module B { }");
    ResolveOnThisThread(program);
    Assert.Equal(0, reporter.ErrorCount);
    Dafny.Type.ResetScopes();
    Dafny.Type.EnableScopes();
    foreach (var _ in program.Modules()) {
      break;
    }
    var visible = Dafny.Type.GetScope();
    Dafny.Type.DisableScopes();
    Assert.Null(visible);
  }

  private static async Task<(Dafny.Program Program, ErrorReporter Reporter)> Parse(string source) {
    var reporter = new BatchErrorReporter(DafnyOptions.CreateUsingOldParser(TextWriter.Null));
    var parse = await ProgramParser.Parse(source, new Uri("untitled:scopes.dfy"), reporter);
    return (parse.Program, reporter);
  }

  /// The scopes belong to a thread, so resolution has to run on the one that checks them
  private static void ResolveOnThisThread(Dafny.Program program) {
    Assert.True(new ProgramResolver(program).Resolve(CancellationToken.None).IsCompletedSuccessfully);
  }
}
