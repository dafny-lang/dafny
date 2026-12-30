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

  private static readonly Option<uint> TopX = new("--worst-amount") {
    Description = $"Configures the amount of worst performing verification tasks that are reported.",
    DefaultValueFactory = _ => 10U
  };

  private static readonly Option<uint?> MaxResourceDeviation = new("--max-resource-deviation") {
    Description = "Report an error for each assertion batch whose resource count varies too much between mutations, " +
                  "meaning that its relative standard deviation (the standard deviation divided by the mean) is above this percentage. " +
                  "Requires --mutations to be at least 2.",
    HelpName = "percentage"
  };

  private static readonly Option<uint> RandomSeed = new("--random-seed") {
    Description = $"Turn on randomization of the input that Dafny passes to the SMT solver and turn on randomization in the SMT solver itself. Certain Dafny proofs are complex in the sense that changes to the proof that preserve its meaning may cause its verification result to change. This option simulates meaning-preserving changes to the proofs without requiring the user to actually make those changes. The proof changes are renaming variables and reordering declarations in the SMT input passed to the solver, and setting solver options that have similar effects.",
    DefaultValueFactory = _ => 0U
  };

  private static readonly Option<uint> Mutations = new("--mutations") {
    Description = $"Attempt to verify each proof n times with n random seeds, each seed derived from the previous one. {RandomSeed.NameWithoutDashes()} can be used to specify the first seed, which will otherwise be 0.",
    DefaultValueFactory = _ => 1U,
    HelpName = "n"
  };

  public static Command Create() {
    var result = new Command("measure-complexity", "(Experimental) Measure the complexity of verifying the program.");
    result.Add(DafnyCommands.FilesArgument);
    foreach (var option in Options) {
      result.Add(option);
    }
    DafnyNewCli.SetHandlerUsingDafnyOptionsContinuation(result, (options, _) => Execute(options));
    return result;
  }

  private static async Task<int> Execute(DafnyOptions options) {
    options.ResolveOnlyUsedLibraryModules = true;
    if (options.Get(CommonOptionBag.VerificationCoverageReport) != null) {
      options.TrackVerificationCoverage = true;
    }

    var compilation = CliCompilation.Create(options);
    compilation.Start();

    if (options.Get(MaxResourceDeviation) != null && options.Get(Mutations) < 2) {
      compilation.Compilation.Reporter.Error(MessageSource.Project, Token.Cli,
        $"{MaxResourceDeviation.Name} requires {Mutations.Name} to be at least 2");
      return await compilation.GetAndReportExitCode();
    }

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

      await RunVerificationIterations(options, compilation, resolution.ResolvedProgram.ProofDependencyManager,
        verificationResults);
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

    long totalResources = 0;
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

  private class BatchStatistics(string scopeId, int vcNum, IOrigin origin) {
    public string ScopeId { get; } = scopeId;
    public int VcNum { get; } = vcNum;
    public IOrigin Origin { get; } = origin;
    public int BatchesInScope { get; set; } = 1;
    public List<long> ResourceCounts { get; } = new();
    public int FailedMutations { get; set; }

    /// <summary>
    /// The name that the CSV logger also uses, such as "M (correctness) (assertion batch 4)".
    /// </summary>
    public string Name => BatchesInScope > 1 ? $"{ScopeId} (assertion batch {VcNum})" : ScopeId;

    public double Mean => ResourceCounts.Count == 0 ? 0 : ResourceCounts.Average();

    /// <summary>
    /// The population standard deviation of the resource count divided by its mean, as a percentage
    /// rounded to the one decimal that is printed.
    /// </summary>
    public double RelativeStandardDeviation {
      get {
        var mean = Mean;
        if (mean == 0) {
          return 0;
        }
        var variance = ResourceCounts.Average(count => (count - mean) * (count - mean));
        return Math.Round(100 * Math.Sqrt(variance) / mean, 1);
      }
    }
  }

  /// <summary>
  /// When there is more than one mutation, reports which assertion batches verified with some mutations but not with others,
  /// and which assertion batches have the largest relative standard deviation in their resource count.
  /// </summary>
  public static async Task ReportBrittleness(
    CliCompilation cliCompilation,
    IObservable<CanVerifyResult> verificationResults) {

    var options = cliCompilation.Options;
    var statistics = new Dictionary<(string ScopeId, int VcNum), BatchStatistics>();
    verificationResults.Subscribe(result => {
      foreach (var scope in result.Results.GroupBy(taskResult => taskResult.Task.ScopeId)) {
        var batchesInScope = scope.Count();
        foreach (var taskResult in scope) {
          var key = (scope.Key, taskResult.Result.VcNum);
          if (!statistics.TryGetValue(key, out var batch)) {
            var origin = new SourceOrigin(BoogieGenerator.ToDafnyToken(taskResult.Task.Token).ReportingRange);
            batch = new BatchStatistics(key.Key, key.VcNum, origin);
            statistics[key] = batch;
          }
          batch.BatchesInScope = Math.Max(batch.BatchesInScope, batchesInScope);
          batch.ResourceCounts.Add(taskResult.Result.ResourceCount);
          if (taskResult.Result.Outcome != SolverOutcome.Valid) {
            batch.FailedMutations++;
          }
        }
      }
    }, e => { }, () => { });
    await verificationResults.WaitForComplete();

    var mutations = options.Get(Mutations);
    if (mutations < 2) {
      return;
    }

    // Several batches can share a location, and results arrive in completion order,
    // so ties are broken by scope and batch number to keep the output deterministic.
    var batches = statistics.Values.
      OrderBy(batch => batch.Origin.OriginToString(options)).
      ThenBy(batch => batch.ScopeId, StringComparer.Ordinal).
      ThenBy(batch => batch.VcNum).ToList();
    var brittle = batches.
      Where(batch => batch.FailedMutations > 0 && batch.FailedMutations < batch.ResourceCounts.Count).ToList();
    var mostVariable = batches.
      Where(batch => batch.ResourceCounts.Count > 1).
      OrderByDescending(batch => batch.RelativeStandardDeviation).
      Take((int)options.Get(TopX)).ToList();

    await using (var sw = options.OutputWriter.StatusWriter()) {
      await sw.WriteLineAsync(
        $"{brittle.Count} of {batches.Count} assertion batches verified with some of the {mutations} mutations but not with others");
      foreach (var batch in brittle) {
        await sw.WriteLineAsync(
          $"{batch.Origin.OriginToString(options)}: {batch.Name} failed with {batch.FailedMutations} of {batch.ResourceCounts.Count} mutations");
      }

      await sw.WriteLineAsync(
        $"The {mostVariable.Count} assertion batches with the highest relative standard deviation of their resource count:");
      foreach (var batch in mostVariable) {
        await sw.WriteLineAsync(
          $"{batch.Origin.OriginToString(options)}: {batch.Name}: mean {batch.Mean:F0}, relative standard deviation {batch.RelativeStandardDeviation:F1}%");
      }
    }

    var maxDeviation = options.Get(MaxResourceDeviation);
    if (maxDeviation == null) {
      return;
    }
    foreach (var batch in batches) {
      if (batch.ResourceCounts.Count > 1 && batch.RelativeStandardDeviation > maxDeviation.Value) {
        cliCompilation.Compilation.Reporter.Error(MessageSource.Verifier, ResolutionErrors.ErrorId.none, batch.Origin,
          $"the resource count of {batch.Name} varies too much between mutations: " +
          $"its relative standard deviation is {batch.RelativeStandardDeviation:F1}%, above the limit of {maxDeviation.Value}% " +
          $"set by {MaxResourceDeviation.Name}");
      }
    }
  }

  private static async Task RunVerificationIterations(DafnyOptions options, CliCompilation compilation,
    ProofDependencyManager proofDependencyManager, IObserver<CanVerifyResult> verificationResultsObserver) {
    int iterationSeed = (int)options.Get(RandomSeed);
    var random = new Random(iterationSeed);
    var iterations = (int)options.Get(Mutations);
    foreach (var mutation in Enumerable.Range(0, iterations)) {
      await options.OutputWriter.Status(
        $"Starting verification of mutation {mutation + 1}/{iterations} with seed {iterationSeed}");
      if (mutation > 0) {
        // Each mutation translates the program again, which registers new proof dependencies.
        // Without this, the ones from earlier mutations look unused and cause spurious warnings.
        proofDependencyManager.ClearPotentialDependencies();
      }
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
