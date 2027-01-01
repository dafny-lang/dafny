using System;
using System.Collections.Generic;
using System.Linq;
using Xunit;
using Xunit.v3;
using XUnitExtensions;

namespace IntegrationTests;

public class TestCollectionShardFilterTest {
  private static readonly XunitTestAssembly Assembly =
    new(typeof(TestCollectionShardFilterTest).Assembly, configFilePath: null);

  private static XunitTestCollection Collection(string name) =>
    new(Assembly, null, false, "Test collection for " + name);

  private static List<XunitTestCollection> Shard(IReadOnlyCollection<XunitTestCollection> collections,
    IReadOnlyDictionary<string, double> durations, int shard, int numShards) =>
    TestCollectionShardFilter.SelectByDuration(collections, durations, shard, numShards).ToList();

  [Fact]
  public void EveryCollectionRunsInExactlyOneShard() {
    var random = new Random(7);
    var collections = Enumerable.Range(0, 200).Select(i => Collection($"test{i}.dfy")).ToList();
    var durations = collections.Where((_, i) => i % 5 != 0)
      .ToDictionary(TestCollectionShardFilter.DurationsKey, _ => Math.Round(random.NextDouble() * 100, 1));
    foreach (var numShards in new[] { 1, 2, 5, 10, 300 }) {
      // Each shard is a process of its own, which may see the collections in another order.
      var shards = Enumerable.Range(1, numShards)
        .Select(s => Shard(collections.OrderBy(_ => random.Next()).ToList(), durations, s, numShards)).ToList();
      Assert.Equal(collections.Select(c => c.TestCollectionDisplayName).Order(),
        shards.SelectMany(s => s).Select(c => c.TestCollectionDisplayName).Order());
    }
  }

  [Fact]
  public void LongestCollectionsAreDealtFirstToTheLeastLoadedShard() {
    var durations = new Dictionary<string, double> {
      ["a.dfy"] = 10,
      ["b.dfy"] = 6,
      ["c.dfy"] = 5,
      ["d.dfy"] = 4,
      ["e.dfy"] = 1
    };
    // f.dfy is not listed, so it counts as the average: 5.2.
    var collections = new[] { "e.dfy", "d.dfy", "c.dfy", "b.dfy", "a.dfy", "f.dfy" }.Select(Collection).ToList();
    // a (10) -> 1; b (6) -> 2; f (5.2) -> 2, now 11.2; c (5) -> 1, now 15; d (4) -> 2, now 15.2; e (1) -> 1.
    Assert.Equal(new[] { "a.dfy", "c.dfy", "e.dfy" },
      Shard(collections, durations, 1, 2).Select(TestCollectionShardFilter.DurationsKey));
    Assert.Equal(new[] { "b.dfy", "f.dfy", "d.dfy" },
      Shard(collections, durations, 2, 2).Select(TestCollectionShardFilter.DurationsKey));
  }

  [Fact]
  public void WithoutDurationsTheCollectionsAreDealtOutInTurnByName() {
    var collections = new[] { "d.dfy", "b.dfy", "a.dfy", "c.dfy", "e.dfy" }.Select(Collection).ToList();
    var none = new Dictionary<string, double>();
    Assert.Equal(new[] { "a.dfy", "c.dfy", "e.dfy" },
      Shard(collections, none, 1, 2).Select(TestCollectionShardFilter.DurationsKey));
    Assert.Equal(new[] { "b.dfy", "d.dfy" },
      Shard(collections, none, 2, 2).Select(TestCollectionShardFilter.DurationsKey));
  }

  [Fact]
  public void ClassCollectionsAreKeyedByTheClassName() {
    // Scripts/test-durations.py writes a class's tests under the class name.
    Assert.Equal(typeof(TestCollectionShardFilterTest).FullName,
      TestCollectionShardFilter.DurationsKey(TestContext.Current.TestCollection!));
    // A named collection, like DafnyLanguageServer.Test's, keeps its name.
    Assert.Equal("Sequential Collection",
      TestCollectionShardFilter.DurationsKey(new XunitTestCollection(Assembly, null, false, "Sequential Collection")));
  }

  [Fact]
  public void TheDurationsFileIsNextToTheTestAssembly() {
    // Without it, the shards are dealt out by name alone.
    Assert.NotEmpty(TestCollectionShardFilter.ReadDurations());
  }
}
