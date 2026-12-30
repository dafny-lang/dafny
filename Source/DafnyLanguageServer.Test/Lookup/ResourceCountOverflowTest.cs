using System;
using System.Collections.Generic;
using System.Linq;
using System.Reactive.Linq;
using System.Threading;
using System.Threading.Tasks;
using Microsoft.Boogie;
using Dafny.LanguageServer.IntegrationTest.Util;
using Dafny.LanguageServer.Language;
using Microsoft.Extensions.DependencyInjection;
using Microsoft.Extensions.Logging;
using OmniSharp.Extensions.LanguageServer.Server;
using VC;
using Xunit;

namespace Dafny.LanguageServer.IntegrationTest.Lookup;

using Boogie = Microsoft.Boogie;

public class ResourceCountOverflowTest(ITestOutputHelper output) : ClientBasedLanguageServerTest(output) {

  protected override void ServerOptionsAction(LanguageServerOptions serverOptions) {
    serverOptions.Services.AddSingleton<IProgramVerifier>(serviceProvider => new ExpensiveVerifier(
      new DafnyProgramVerifier(serviceProvider.GetRequiredService<ILogger<DafnyProgramVerifier>>())));
  }

  [Fact]
  public async Task MethodHoverReportsTotalWiderThanInt() {
    var documentItem = await CreateOpenAndWaitForResolve("""
      method {:isolate_assertions} M() {
        assert true;
        assert true;
      }
      """);
    await AssertVerificationHoverMatches(documentItem, (0, 29), "- Total resource usage: 4.29G RU");
  }

  class ExpensiveVerifier(IProgramVerifier verifier) : IProgramVerifier {
    public async Task<IReadOnlyList<IVerificationTask>> GetVerificationTasksAsync(ExecutionEngine engine,
      ResolutionResult resolution, ModuleDefinition moduleDefinition, CancellationToken cancellationToken) {
      var tasks = await verifier.GetVerificationTasksAsync(engine, resolution, moduleDefinition, cancellationToken);
      return tasks.Select(task => new ExpensiveTask(task)).ToList();
    }
  }

  class ExpensiveTask(IVerificationTask task) : IVerificationTask {
    public IVerificationTask FromSeed(int newSeed) => new ExpensiveTask(task.FromSeed(newSeed));
    public IVerificationStatus CacheStatus => task.CacheStatus;
    public ManualSplit Split => task.Split;
    public Boogie.IToken ScopeToken => task.ScopeToken;
    public string ScopeId => task.ScopeId;
    public Boogie.IToken Token => task.Token;
    public bool IsIdle => task.IsIdle;
    public void Cancel() => task.Cancel();

    public IObservable<IVerificationStatus>? TryRun() {
      return task.TryRun()?.Select(status => status is Completed completed
        ? new Completed(completed.Result with { ResourceCount = int.MaxValue })
        : status);
    }
  }
}
