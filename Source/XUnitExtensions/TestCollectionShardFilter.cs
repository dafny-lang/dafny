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
    /// <summary>
    /// The file next to a test assembly that says how long its test collections take, in seconds,
    /// keyed by display name without the "Test collection for " prefix. Scripts/test-durations.py
    /// writes it from the .trx files of a CI run.
    /// </summary>
    public const string DurationsFileName = "test-durations.json";

    private const string CollectionPrefix = "Test collection for ";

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

        var durations = ReadDurations(testCollections.FirstOrDefault()?.TestAssembly.AssemblyPath);
        if (durations != null) {
          return SelectByDuration(testCollections, durations, shard, numShards);
        }
        return sorted.Where((_, index) => index % numShards == shard - 1).ToList();
      }

      return sorted.ToList();
    }

    /// <summary>
    /// Deals the collections out longest first, each to the shard with the least work so far, and returns
    /// the requested shard's collections, longest first. Every shard computes the same assignment, so
    /// together they run each collection exactly once. A collection the durations do not list counts as
    /// an average one.
    /// </summary>
    public static IReadOnlyCollection<TTestCollection> SelectByDuration<TTestCollection>(
      IReadOnlyCollection<TTestCollection> testCollections, IReadOnlyDictionary<string, double> durations,
      int shard, int numShards) where TTestCollection : ITestCollection {
      var averageDuration = durations.Count == 0 ? 1.0 : durations.Values.Average();
      var weighted = testCollections
        .Select(c => (Collection: c, Duration: durations.GetValueOrDefault(DurationsKey(c), averageDuration)))
        .OrderByDescending(c => c.Duration)
        .ThenBy(c => c.Collection.TestCollectionDisplayName, StringComparer.Ordinal);
      var loads = new double[numShards];
      var selected = new List<TTestCollection>();
      foreach (var (collection, duration) in weighted) {
        var least = 0;
        for (var i = 1; i < numShards; i++) {
          if (loads[i] < loads[least]) {
            least = i;
          }
        }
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
    /// Both are keyed by the name in between.
    /// </summary>
    public static string DurationsKey(ITestCollection collection) {
      var name = collection.TestCollectionDisplayName;
      if (!name.StartsWith(CollectionPrefix, StringComparison.Ordinal)) {
        return name;
      }
      name = name[CollectionPrefix.Length..];
      return ClassCollectionId.Replace(name, "");
    }

    private static readonly Regex ClassCollectionId = new(@" \(id: [^()]+\)$");

    private static IReadOnlyDictionary<string, double>? ReadDurations(string? assemblyPath) {
      var directory = assemblyPath == null ? null : Path.GetDirectoryName(assemblyPath);
      var path = Path.Join(directory ?? AppContext.BaseDirectory, DurationsFileName);
      if (!File.Exists(path)) {
        return null;
      }
      return JsonSerializer.Deserialize<Dictionary<string, double>>(File.ReadAllText(path))
             ?? throw new InvalidOperationException($"{path} does not hold a JSON object");
    }
  }
}
