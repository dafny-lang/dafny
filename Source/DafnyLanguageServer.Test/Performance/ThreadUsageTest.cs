using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.Threading;
using System.Threading.Tasks;
using Microsoft.Boogie;
using Microsoft.Dafny.LanguageServer.IntegrationTest.Util;
using Microsoft.Dafny.LanguageServer.Language;
using Microsoft.Extensions.DependencyInjection;
using Microsoft.Extensions.Logging;
using OmniSharp.Extensions.LanguageServer.Server;
using Xunit;
using Xunit.Sdk;
using Range = OmniSharp.Extensions.LanguageServer.Protocol.Models.Range;

namespace Microsoft.Dafny.LanguageServer.IntegrationTest.Performance;

[Collection("Sequential Collection")]  // Seems to deadlock when run in parallel
public class ThreadUsageTest : ClientBasedLanguageServerTest {

  private readonly TaskCompletionSource<ExecutionEngine> verificationEngine = new();

  protected override void ServerOptionsAction(LanguageServerOptions serverOptions) {
    serverOptions.Services.AddSingleton<IProgramVerifier>(serviceProvider => new EngineRecordingVerifier(this,
      new DafnyProgramVerifier(serviceProvider.GetRequiredService<ILogger<DafnyProgramVerifier>>())));
  }

  [Fact]
  public async Task NoExtraThreadAfterEachChange() {
    Exception? lastException = null;
    var history = new List<int>();
    for (var attempt = 0; attempt < 100; attempt++) {
      try {
        var source = "method Foo() { assert false; }";
        var document = await CreateOpenAndWaitForResolve(source);
        var threadCountBefore = Process.GetCurrentProcess().Threads.Count;
        for (var i = 0; i < 10; i++) {
          ApplyChange(ref document, new Range(0, 0, 0, 0), "//comment" + Environment.NewLine);
          await GetLastDiagnostics(document);
        }

        var threadCountAfter = Process.GetCurrentProcess().Threads.Count;
        const int maxThreadCountIncrease = 5;
        var difference = threadCountAfter - threadCountBefore;
        history.Add(difference);
        Assert.InRange(difference, -maxThreadCountIncrease, maxThreadCountIncrease);
        return;
      } catch (InRangeException e) {
        lastException = e;
      }
    }

    logger.LogInformation("Difference history: " + string.Join(", ", history));
    throw lastException!;
  }

  [Fact]
  public async Task NoVerificationThreadAfterDispose() {
    var document = CreateAndOpenTestDocument("method Foo() { }");
    await WaitUntilAllStatusAreCompleted(document);
    var engine = await verificationEngine.Task.WaitAsync(CancellationToken);
    var thread = await engine.LargeThreadTaskFactory.StartNew(() => Thread.CurrentThread);
    Projects.Dispose();
    Assert.True(thread.Join(TimeSpan.FromSeconds(30)));
  }

  class EngineRecordingVerifier(ThreadUsageTest test, IProgramVerifier verifier) : IProgramVerifier {
    public Task<IReadOnlyList<IVerificationTask>> GetVerificationTasksAsync(ExecutionEngine engine,
      ResolutionResult resolution, ModuleDefinition moduleDefinition, CancellationToken cancellationToken) {
      test.verificationEngine.TrySetResult(engine);
      return verifier.GetVerificationTasksAsync(engine, resolution, moduleDefinition, cancellationToken);
    }
  }

  public ThreadUsageTest(ITestOutputHelper output, LogLevel dafnyLogLevel = LogLevel.Information)
    : base(output, dafnyLogLevel) {
  }
}
