using System.Reactive.Subjects;
using System.Text.Json.Nodes;
using DafnyDriver.Commands;
using Microsoft.Boogie;
using Microsoft.Dafny;
using VC;

namespace DafnyDriver.Test;

public class ResourceCountOverflowTest {

  [Fact]
  public void TextLoggerReportsTotalWiderThanInt() {
    using var output = new StringWriter();
    TextVerificationLogger.LogResults(new ProofDependencyManager(), output, ScopeResult());

    Assert.Contains($"  Overall resource count: 2147483648{Environment.NewLine}", output.ToString());
  }

  [Fact]
  public async Task JsonLoggerReportsTotalWiderThanInt() {
    using var output = new StringWriter();
    var options = new DafnyOptions(TextReader.Null, output, TextWriter.Null);
    var logger = new JsonVerificationLogger(new ProofDependencyManager(), options.OutputWriter);
    logger.Initialize(new Dictionary<string, string?>());

    logger.LogScopeResults(ScopeResult());
    await logger.Flush();

    Assert.Equal(2147483648L, LoggedTotal(output));
  }

  [Fact]
  public async Task LegacyJsonLoggerReportsTotalWiderThanInt() {
    using var output = new StringWriter();
    var options = new DafnyOptions(TextReader.Null, output, TextWriter.Null);
    var logger = new LegacyJsonVerificationLogger(new ProofDependencyManager(), options.OutputWriter);
    logger.Initialize(new Dictionary<string, string?>());
    var vcResults = ScopeResult().Results.Select(r => DafnyConsolePrinter.DistillVCResult(r.Result)).ToList();

    logger.LogResults([new DafnyConsolePrinter.ConsoleLogEntry(
      new DafnyConsolePrinter.ImplementationLogEntry("M", Microsoft.Boogie.Token.NoToken),
      new DafnyConsolePrinter.VerificationResultLogEntry(VcOutcome.Correct, TimeSpan.Zero, vcResults, []))]);
    await logger.DisposeAsync();

    Assert.Equal(2147483648L, LoggedTotal(output));
  }

  [Fact]
  public async Task PerformanceStatisticsReportTotalWiderThanInt() {
    using var output = new StringWriter();
    var options = new DafnyOptions(TextReader.Null, output, TextWriter.Null);
    options.Set(VerifyCommand.PerformanceStatisticsOption, 1);

    await Summarize(results => VerifyCommand.ReportVerificationSummary(CliCompilation.Create(options), results));

    Assert.Contains($"Total resources used is 2147483648{Environment.NewLine}", output.ToString());
  }

  [Fact]
  public async Task MeasureComplexityReportsTotalWiderThanInt() {
    using var output = new StringWriter();
    var options = new DafnyOptions(TextReader.Null, output, TextWriter.Null);

    await Summarize(results => MeasureComplexityCommand.ReportResourceSummary(CliCompilation.Create(options), results));

    Assert.Contains($"The total consumed resources are 2147483648{Environment.NewLine}", output.ToString());
  }

  private static async Task Summarize(Func<IObservable<CanVerifyResult>, Task> summarize) {
    var results = new Subject<CanVerifyResult>();
    var summary = summarize(results);
    results.OnNext(new CanVerifyResult(null!, ScopeResult().Results));
    results.OnCompleted();
    await summary;
  }

  private static long LoggedTotal(StringWriter output) {
    var scope = Assert.Single(JsonNode.Parse(output.ToString())!["verificationResults"]!.AsArray())!;
    return scope["resourceCount"]!.GetValue<long>();
  }

  private static VerificationScopeResult ScopeResult() {
    var results = new[] { int.MaxValue, 1 }.Select((resourceCount, vcNum) => new VerificationTaskResult(null!,
      new VerificationRunResult(vcNum, 0, DateTime.UnixEpoch, SolverOutcome.Valid, TimeSpan.Zero, 0, null!,
        [], [], resourceCount, null, []))).ToList();
    return new VerificationScopeResult(new VerificationScope("M", Microsoft.Boogie.Token.NoToken), results);
  }
}
