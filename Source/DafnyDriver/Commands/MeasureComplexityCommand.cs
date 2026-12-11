using System;
using System.Collections.Generic;
using System.CommandLine;
using System.IO;
using System.Linq;
using System.Reactive.Subjects;
using System.Threading;
using System.Threading.Tasks;
using DafnyCore;
using DafnyDriver.Commands;
using Microsoft.Boogie;
using VC;

namespace Microsoft.Dafny;

static class MeasureComplexityCommand {
  public static IEnumerable<Option> Options => new Option[] {
    Mutations,
    RandomSeed,
    TopX,
    MaxResourceDeviation,
    VerifyCommand.FilterSymbol,
    VerifyCommand.FilterPosition,
  }.Concat(DafnyCommands.VerificationOptions).
    Concat(DafnyCommands.ResolverOptions).
    Concat(DafnyCommands.ConsoleOutputOptions);

  static MeasureComplexityCommand() {
    DafnyOptions.RegisterLegacyBinding(Mutations, (o, v) => o.RandomizeVcIterations = (int)v);
    DafnyOptions.RegisterLegacyBinding(RandomSeed, (o, v) => o.RandomSeed = (int)v);

    OptionRegistry.RegisterOption(Mutations, OptionScope.Cli);
    OptionRegistry.RegisterOption(RandomSeed, OptionScope.Cli);
    OptionRegistry.RegisterOption(TopX, OptionScope.Cli);
    OptionRegistry.RegisterOption(MaxResourceDeviation, OptionScope.Cli);
  }

  private static readonly Option<uint> TopX = new("--worst-amount", () => 10U,
    $"Configures the amount of worst performing verification tasks that are reported.");

  private static readonly Option<uint?> MaxResourceDeviation = new("--max-resource-deviation", () => null,
    "Report an error for each symbol whose resource count varies too much between mutations, " +
    "meaning that its relative standard deviation (the standard deviation divided by the mean) is above this percentage. " +
    "Only applies when --mutations is at least 2.") {
    ArgumentHelpName = "percentage"
  };

  private static readonly Option<uint> RandomSeed = new("--random-seed", () => 0U,
    $"Turn on randomization of the input that Dafny passes to the SMT solver and turn on randomization in the SMT solver itself. Certain Dafny proofs are complex in the sense that changes to the proof that preserve its meaning may cause its verification result to change. This option simulates meaning-preserving changes to the proofs without requiring the user to actually make those changes. The proof changes are renaming variables and reordering declarations in the SMT input passed to the solver, and setting solver options that have similar effects.");

  private static readonly Option<uint> Mutations = new("--mutations", () => 1U,
    $"Attempt to verify each proof n times with n random seeds, each seed derived from the previous one. {RandomSeed.Name} can be used to specify the first seed, which will otherwise be 0.") {
    ArgumentHelpName = "n"
  };

  public static Command Create() {
    var result = new Command("measure-complexity", "(Experimental) Measure the complexity of verifying the program.");
    result.AddArgument(DafnyCommands.FilesArgument);
    foreach (var option in Options) {
      result.AddOption(option);
    }
    DafnyNewCli.SetHandlerUsingDafnyOptionsContinuation(result, (options, _) => Execute(options));
    return result;
  }

  private static async Task<int> Execute(DafnyOptions options) {
    if (options.Get(CommonOptionBag.VerificationCoverageReport) != null) {
      options.TrackVerificationCoverage = true;
    }

    var compilation = CliCompilation.Create(options);
    compilation.Start();

    var resolution = await compilation.Resolution;
    if (resolution != null) {
      Subject<CanVerifyResult> verificationResults = new();

      // We should redesign the output of this command 
      // It should start out with a summary that reports how many proofs are brittle, and shows statistical data,
      // such as averages and standard-deviations.
      // For error diagnostics, we should group duplicates and say how often they occur.
      // Performance data of individual verification tasks (VCs) should be grouped by VcNum (the assertion batch).
      VerifyCommand.ReportVerificationDiagnostics(compilation, verificationResults);
      var summaryReported = ReportResourceSummary(compilation, verificationResults);
      var brittlenessReported = ReportBrittleness(compilation, verificationResults);
      var proofDependenciesReported = VerifyCommand.ReportProofDependencies(compilation, resolution, verificationResults);
      var verificationResultsLogged = VerifyCommand.LogVerificationResults(compilation, resolution, verificationResults);

      await RunVerificationIterations(options, compilation, verificationResults);
      await summaryReported;
      await brittlenessReported;
      await verificationResultsLogged;
      await proofDependenciesReported;
    }

    return await compilation.GetAndReportExitCode();
  }

  public static async Task ReportResourceSummary(
    CliCompilation cliCompilation,
    IObservable<CanVerifyResult> verificationResults) {

    PriorityQueue<VerificationTaskResult, int> worstPerformers = new();

    var totalResources = 0;
    var worstAmount = cliCompilation.Options.Get(TopX);
    verificationResults.Subscribe(result => {
      foreach (var taskResult in result.Results) {
        var runResult = taskResult.Result;
        totalResources += runResult.ResourceCount;
        worstPerformers.Enqueue(taskResult, runResult.ResourceCount);
        if (worstPerformers.Count > worstAmount) {
          worstPerformers.Dequeue();
        }
      }
    });
    await verificationResults.WaitForComplete();
    var decreasingWorst = new Stack<VerificationTaskResult>();
    while (worstPerformers.Count > 0) {
      decreasingWorst.Push(worstPerformers.Dequeue());
    }

    await using var sw = cliCompilation.Options.OutputWriter.StatusWriter();
    await sw.WriteLineAsync($"The total consumed resources are {totalResources}");
    await sw.WriteLineAsync($"The most demanding {worstAmount} verification tasks consumed these resources:");
    foreach (var performer in decreasingWorst) {
      var location = BoogieGenerator.ToDafnyToken(performer.Task.Token).OriginToString(cliCompilation.Options);
      await sw.WriteLineAsync($"{location}: {performer.Result.ResourceCount}");
    }
  }

  private class SymbolStatistics {
    public readonly List<long> ResourceCounts = new();
    public int FailedMutations;

    public double Mean => ResourceCounts.Count == 0 ? 0 : ResourceCounts.Average();

    /// <summary>
    /// The population standard deviation of the resource count divided by its mean, as a percentage.
    /// </summary>
    public double RelativeStandardDeviation {
      get {
        var mean = Mean;
        if (mean == 0) {
          return 0;
        }
        var variance = ResourceCounts.Average(count => (count - mean) * (count - mean));
        return 100 * Math.Sqrt(variance) / mean;
      }
    }
  }

  /// <summary>
  /// When there is more than one mutation, reports which symbols verified with some mutations but not with others,
  /// and which symbols have the largest relative standard deviation in their resource count.
  /// </summary>
  public static async Task ReportBrittleness(
    CliCompilation cliCompilation,
    IObservable<CanVerifyResult> verificationResults) {

    var options = cliCompilation.Options;
    var statistics = new Dictionary<ICanVerify, SymbolStatistics>();
    verificationResults.Subscribe(result => {
      if (!statistics.TryGetValue(result.CanVerify, out var symbol)) {
        symbol = new SymbolStatistics();
        statistics[result.CanVerify] = symbol;
      }
      symbol.ResourceCounts.Add(result.Results.Sum(taskResult => (long)taskResult.Result.ResourceCount));
      if (result.Results.Any(taskResult => taskResult.Result.Outcome != SolverOutcome.Valid)) {
        symbol.FailedMutations++;
      }
    }, e => { }, () => { });
    await verificationResults.WaitForComplete();

    var mutations = options.Get(Mutations);
    if (mutations < 2) {
      return;
    }

    string Location(ICanVerify canVerify) => canVerify.Origin.OriginToString(options);

    var brittle = statistics.
      Where(entry => entry.Value.FailedMutations > 0 && entry.Value.FailedMutations < entry.Value.ResourceCounts.Count).
      OrderBy(entry => Location(entry.Key)).ToList();
    var mostVariable = statistics.
      Where(entry => entry.Value.ResourceCounts.Count > 1).
      OrderByDescending(entry => entry.Value.RelativeStandardDeviation).
      ThenBy(entry => Location(entry.Key)).
      Take((int)options.Get(TopX)).ToList();

    await using (var sw = options.OutputWriter.StatusWriter()) {
      await sw.WriteLineAsync(
        $"{brittle.Count} of {statistics.Count} symbols verified with some of the {mutations} mutations but not with others");
      foreach (var (canVerify, symbol) in brittle) {
        await sw.WriteLineAsync(
          $"{Location(canVerify)}: {canVerify.FullDafnyName} failed with {symbol.FailedMutations} of {symbol.ResourceCounts.Count} mutations");
      }

      await sw.WriteLineAsync(
        $"The {mostVariable.Count} symbols with the highest relative standard deviation of their resource count:");
      foreach (var (canVerify, symbol) in mostVariable) {
        await sw.WriteLineAsync(
          $"{Location(canVerify)}: {canVerify.FullDafnyName}: mean {symbol.Mean:F0}, relative standard deviation {symbol.RelativeStandardDeviation:F1}%");
      }
    }

    var maxDeviation = options.Get(MaxResourceDeviation);
    if (maxDeviation == null) {
      return;
    }
    foreach (var (canVerify, symbol) in statistics.OrderBy(entry => Location(entry.Key))) {
      if (symbol.ResourceCounts.Count > 1 && symbol.RelativeStandardDeviation > maxDeviation.Value) {
        cliCompilation.Compilation.Reporter.Error(MessageSource.Verifier, ResolutionErrors.ErrorId.none, canVerify.Origin,
          $"the resource count of {canVerify.FullDafnyName} varies too much between mutations: " +
          $"its relative standard deviation is {symbol.RelativeStandardDeviation:F1}%, above the limit of {maxDeviation.Value}% " +
          $"set by --{MaxResourceDeviation.Name}");
      }
    }
  }

  private static async Task RunVerificationIterations(DafnyOptions options, CliCompilation compilation,
    IObserver<CanVerifyResult> verificationResultsObserver) {
    int iterationSeed = (int)options.Get(RandomSeed);
    var random = new Random(iterationSeed);
    var iterations = (int)options.Get(Mutations);
    foreach (var mutation in Enumerable.Range(0, iterations)) {
      await options.OutputWriter.Status(
        $"Starting verification of mutation {mutation + 1}/{iterations} with seed {iterationSeed}");
      try {
        await foreach (var result in compilation.VerifyAllLazily(iterationSeed)) {
          verificationResultsObserver.OnNext(result);
        }
      } catch (Exception e) {
        verificationResultsObserver.OnError(e);
      }
      iterationSeed = random.Next();
    }
    verificationResultsObserver.OnCompleted();
  }
}
