using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Threading.Tasks;
using Microsoft.Extensions.FileSystemGlobbing;
using Microsoft.Extensions.FileSystemGlobbing.Abstractions;
using Xunit;
using Xunit.Sdk;
using Xunit.v3;

namespace XUnitExtensions {
  public class FileDataAttribute : DataAttribute {
    public string? Directory { get; set; }
    public string[]? Includes { get; set; }
    public string[]? Excludes { get; set; }

    public override ValueTask<IReadOnlyCollection<ITheoryDataRow>> GetData(MethodInfo testMethod, DisposalTracker disposalTracker) {
      var matcher = new Matcher();

      if (Includes != null) {
        foreach (var include in Includes) {
          matcher.AddInclude(include);
        }
      }

      if (Excludes != null) {
        foreach (var exclude in Excludes) {
          matcher.AddExclude(exclude);
        }
      }

      var basePath = Directory ?? Path.Combine("TestFiles", testMethod.DeclaringType!.Name, testMethod.Name);
      var result = matcher.Execute(new DirectoryInfoWrapper(new DirectoryInfo(basePath)));
      if (!result.HasMatches) {
        throw new ArgumentException("No matching files found: " + this);
      }

      IReadOnlyCollection<ITheoryDataRow> rows = result.Files.Select(file => {
        var row = new FileTheoryDataRow(Path.Join(basePath, file.Stem)) {
          TestDisplayName = file.Stem,
          // Leaves the arguments out of the display name
          Label = "",
          // What DataAttribute.ConvertDataRow passes on to the rows of other data attributes
          DisableParallelization = DisableParallelization,
          Explicit = ExplicitAsNullable,
          Skip = Skip,
          SkipType = SkipType,
          SkipUnless = SkipUnless,
          SkipWhen = SkipWhen,
          Timeout = TimeoutAsNullable,
        };
        TestIntrospectionHelper.MergeTraitsInto(row.Traits, Traits);
        return row;
      }).ToList<ITheoryDataRow>();
      return new(rows);
    }

    public override bool SupportsDiscoveryEnumeration() => true;
  }
}
