// Copyright by the contributors to the Dafny Project
// SPDX-License-Identifier: MIT

#nullable disable
using System.Collections.Generic;
using System.CommandLine;
using System.IO;
using System.Linq;
using System.Threading.Tasks;
using DafnyCore;

namespace Microsoft.Dafny;

static class CoverageReportCommand {

  public static readonly Option<CoverageLabel?> OnlyLabelOption = new("--only-label") {
    Description = "Skip coverage labels other than the given one, after merging labels from the input reports."
  };

  public static IEnumerable<Option> Options =>
    new Option[] {
      CommonOptionBag.NoTimeStampForCoverageReport,
      OnlyLabelOption
    };

  static CoverageReportCommand() {
    ReportsArgument = new("reports") {
      Description = "directories with coverage reports to be merged",
      CustomParser = r => {
        return r.Tokens.Where(t => !string.IsNullOrEmpty(t.Value)).Select(t => new FileInfo(t.Value)).ToList();
      },
      DefaultValueFactory = _ => new List<FileInfo>()
    };
    OptionRegistry.RegisterOption(OnlyLabelOption, OptionScope.Cli);
  }

  // FilesArgument is intended for Dafny files, so CoverageReportCommand adds its own argument instead
  public static Argument<List<FileInfo>> ReportsArgument { get; }
  public static readonly Argument<string> OutDirArgument = new("outDir") {
    Description = @"directory in which to save the combined coverage report"
  };

  public static Command Create() {
    var result = new Command("merge-coverage-reports",
      "Merge several previously generated coverage reports together.");
    result.Add(OutDirArgument);
    result.Add(ReportsArgument);
    foreach (var option in Options) {
      result.Add(option);
    }

    DafnyNewCli.SetHandlerUsingDafnyOptionsContinuation(result, async (options, _) => {
      var coverageReporter = new CoverageReporter(options);
      await coverageReporter.Merge(options.Get(ReportsArgument).ConvertAll(fileInfo => fileInfo.FullName),
        options.Get(OutDirArgument));
      return 0;
    });
    return result;
  }
}
