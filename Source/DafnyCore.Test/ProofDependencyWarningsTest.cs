using DafnyCore.Verifier;
using Microsoft.Boogie;
using Microsoft.Dafny;
using VC;
using IToken = Microsoft.Boogie.IToken;
using Token = Microsoft.Dafny.Token;

namespace DafnyCore.Test;

public class ProofDependencyWarningsTest {
  private static readonly TimeSpan MaxWait = TimeSpan.FromMinutes(1);

  /// Two reports at once, as the language server makes them for documents in two projects: B starts while A is
  /// reading its verification results. A's unused requires clause must still be reported to A.
  [Fact]
  public async Task ConcurrentReportsKeepTheirOwnState() {
    var optionsA = DafnyOptions.CreateUsingOldParser(TextWriter.Null);
    optionsA.Set(CommonOptionBag.WarnRedundantAssumptions, true);
    var reporterA = new BatchErrorReporter(optionsA);
    var managerA = new ProofDependencyManager();
    managerA.SetCurrentDefinition("A", null);
    var requires = new Token(1, 1) { Uri = new Uri("file:///a.dfy") };
    managerA.GetProofDependencyId(new RequiresDependency(requires, Expression.CreateBoolLiteral(requires, true)));

    using var aReading = new ManualResetEventSlim();
    using var bReading = new ManualResetEventSlim();
    using var aDone = new ManualResetEventSlim();
    var a = Task.Run(() => {
      try {
        ProofDependencyWarnings.ReportSuspiciousDependencies(optionsA,
          Results(aReading, bReading, [new VerificationTaskResult(new FakeTask("A"), ValidResult())]), reporterA, managerA);
      }
      finally {
        aDone.Set();
      }
    });
    Assert.True(aReading.Wait(MaxWait));
    var optionsB = DafnyOptions.CreateUsingOldParser(TextWriter.Null);
    ProofDependencyWarnings.ReportSuspiciousDependencies(optionsB, Results(bReading, aDone, []),
      new BatchErrorReporter(optionsB), new ProofDependencyManager());
    await a;

    var warning = Assert.Single(reporterA.AllMessages);
    Assert.Equal("unnecessary requires clause", warning.Message);
  }

  /// The results, once `proceed` is set; `reading` is set when the report starts reading them.
  private static IEnumerable<VerificationTaskResult> Results(ManualResetEventSlim reading, ManualResetEventSlim proceed,
    IEnumerable<VerificationTaskResult> results) {
    reading.Set();
    Assert.True(proceed.Wait(MaxWait));
    foreach (var result in results) {
      yield return result;
    }
  }

  private static VerificationRunResult ValidResult() =>
    new(0, 0, DateTime.Now, SolverOutcome.Valid, TimeSpan.Zero, 0, [], [], [], 0, null, []);

  private class FakeTask(string scopeId) : IVerificationTask {
    public string ScopeId => scopeId;
    public IVerificationTask FromSeed(int newSeed) => throw new NotSupportedException();
    public IVerificationStatus CacheStatus => throw new NotSupportedException();
    public ManualSplit Split => throw new NotSupportedException();
    public IToken ScopeToken => throw new NotSupportedException();
    public IToken Token => throw new NotSupportedException();
    public IObservable<IVerificationStatus> TryRun() => throw new NotSupportedException();
    public bool IsIdle => throw new NotSupportedException();
    public void Cancel() => throw new NotSupportedException();
  }
}
