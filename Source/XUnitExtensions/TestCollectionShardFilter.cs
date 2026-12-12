using System;
using System.Collections.Generic;
using System.Linq;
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

        return sorted.Where((_, index) => index % numShards == shard - 1).ToList();
      }

      return sorted.ToList();
    }
  }
}
