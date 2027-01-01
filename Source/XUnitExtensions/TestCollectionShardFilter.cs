using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Text.Json;
using System.Text.RegularExpressions;
using Xunit.Sdk;
using Xunit.v3;

namespace XUnitExtensions {
  public class TestCollectionShardFilter : ITestCollectionOrderer {
    public IReadOnlyCollection<TTestCollection> OrderTestCollections<TTestCollection>(
      IReadOnlyCollection<TTestCollection> testCollections) where TTestCollection : ITestCollection {
      var sorted = testCollections.OrderBy(c => c.TestCollectionDisplayName);

      // Select the requested fraction of the test collections if using the XUNIT_SHARD[_COUNT] environment variables.
      // xUnit.net reports an exception thrown here as a fatal error, and runs no tests.
      var shardEnvVar = Environment.GetEnvironmentVariable("XUNIT_SHARD");
      var numShardsEnvVar = Environment.GetEnvironmentVariable("XUNIT_SHARD_COUNT");
      if (shardEnvVar != null || numShardsEnvVar != null) {
        if (shardEnvVar == null || numShardsEnvVar == null) {
          throw new InvalidOperationException(
            "The XUNIT_SHARD and XUNIT_SHARD_COUNT environment variables must both be provided.");
        }

        var shard = Int32.Parse(shardEnvVar);
        var numShards = Int32.Parse(numShardsEnvVar);
        if (numShards <= 0) {
          throw new InvalidOperationException(
            "XUNIT_SHARD_COUNT must be greater than 0.");
        }
        if (shard <= 0 || shard > numShards) {
          throw new InvalidOperationException(
            "XUNIT_SHARD must be at least 1 and at most XUNIT_SHARD_COUNT.");
        }

        return SelectByDuration(testCollections, ReadDurations(), shard, numShards);
      }

      return sorted.ToList();
    }

    /// <summary>
    /// Deals the collections out longest first, each to the shard with the least work so far, and returns the
    /// requested shard's collections, longest first. Each shard is a process of its own, which may see the
    /// collections in another order, so ties go by name: every shard computes the same assignment, and together
    /// they run each collection exactly once.
    /// </summary>
    public static IReadOnlyCollection<TTestCollection> SelectByDuration<TTestCollection>(
      IReadOnlyCollection<TTestCollection> testCollections, IReadOnlyDictionary<string, double> durations,
      int shard, int numShards) where TTestCollection : ITestCollection {
      // Without durations, every collection weighs the same, which deals them out in turn by name.
      var averageDuration = durations.Count == 0 ? 1.0 : durations.Values.Average();
      var weighted = testCollections
        .Select(c => (Collection: c, Duration: durations.GetValueOrDefault(DurationsKey(c), averageDuration)))
        .OrderByDescending(c => c.Duration)
        .ThenBy(c => c.Collection.TestCollectionDisplayName, StringComparer.Ordinal);
      var loads = new double[numShards];
      var selected = new List<TTestCollection>();
      foreach (var (collection, duration) in weighted) {
        var least = Array.IndexOf(loads, loads.Min());
        loads[least] += duration;
        if (least == shard - 1) {
          selected.Add(collection);
        }
      }
      return selected;
    }

    /// <summary>
    /// A file theory row's collection is "Test collection for " and the row's display name, and xUnit.net calls
    /// a test class's collection "Test collection for " and the class name, followed by " (id: " and a hash.
    /// Both are keyed by the name in between, any other collection by its display name.
    /// </summary>
    public static string DurationsKey(ITestCollection collection) =>
      CollectionName.Replace(collection.TestCollectionDisplayName, "$1");

    private static readonly Regex CollectionName = new(@"^Test collection for (.*?)(?: \(id: [^()]+\))?$");

    /// <summary>
    /// The durations in seconds, by DurationsKey, in the test-durations.json next to the test assembly, which
    /// Scripts/test-durations.py writes.
    /// </summary>
    public static IReadOnlyDictionary<string, double> ReadDurations() {
      var path = Path.Join(AppContext.BaseDirectory, "test-durations.json");
      return (File.Exists(path) ? JsonSerializer.Deserialize<Dictionary<string, double>>(File.ReadAllText(path)) : null)
             ?? new Dictionary<string, double>();
    }
  }
}
