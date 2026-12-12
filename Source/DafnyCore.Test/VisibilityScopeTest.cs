using System.Collections.Concurrent;
using Microsoft.Dafny;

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
}
