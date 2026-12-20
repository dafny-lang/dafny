using System;
using System.Collections.Generic;
using System.IO;
using System.Threading;
using System.Threading.Tasks;
using Microsoft.Boogie;
using Microsoft.Dafny.LanguageServer.Handlers.Custom;
using Microsoft.Dafny.LanguageServer.IntegrationTest.Extensions;
using Microsoft.Dafny.LanguageServer.IntegrationTest.Util;
using Microsoft.Dafny.LanguageServer.Language;
using Microsoft.Dafny.LanguageServer.Workspace;
using Microsoft.Extensions.DependencyInjection;
using Microsoft.Extensions.Logging;
using OmniSharp.Extensions.LanguageServer.Protocol.Document;
using OmniSharp.Extensions.LanguageServer.Protocol.Models;
using OmniSharp.Extensions.LanguageServer.Server;
using Xunit;
using Range = OmniSharp.Extensions.LanguageServer.Protocol.Models.Range;

namespace Microsoft.Dafny.LanguageServer.IntegrationTest.Various;

public class ExceptionTests : ClientBasedLanguageServerTest {

  public bool CrashOnPrepareVerification { get; set; }
  public bool CrashOnLoad { get; set; }

  protected override void ServerOptionsAction(LanguageServerOptions serverOptions) {
    serverOptions.Services
      .AddSingleton<TextDocumentLoader, TextDocumentLoader>()
      .AddSingleton<ITextDocumentLoader>(serviceProvider => new CrashingLoader(this,
        serviceProvider.GetRequiredService<TextDocumentLoader>()))
      .AddSingleton<IProgramVerifier>(serviceProvider => new CrashingVerifier(this,
        new DafnyProgramVerifier(serviceProvider.GetRequiredService<ILogger<DafnyProgramVerifier>>())
    ));
  }

  [Fact]
  public async Task LoadCrashOnOpenRecovery() {
    var source = @"method Foo() { assert true; }";

    CrashOnLoad = true;
    var documentItem = CreateTestDocument(source, "LoadCrashOnOpenRecovery.dfy");
    client.OpenDocument(documentItem);
    var crashDiagnostics = await diagnosticsReceiver.AwaitNextDiagnosticsAsync(CancellationToken);
    Assert.Single(crashDiagnostics);
    Assert.Equal(new Range(0, 0, 0, 1), crashDiagnostics[0].Range);
    Assert.Contains("internal error", crashDiagnostics[0].Message.String);
    CrashOnLoad = false;
    ApplyChange(ref documentItem, new Range(0, 0, 0, 0), " ");
    var recoveredDiagnostics = await GetLastDiagnostics(documentItem);
    Assert.Empty(recoveredDiagnostics);
  }

  [Fact]
  public async Task LoadCrashOnChangeRecover() {
    var source = @"method Foo() { assert true; }";

    var documentItem = CreateTestDocument(source, "LoadCrashOnChangeRecover.dfy");
    client.OpenDocument(documentItem);
    CrashOnLoad = true;
    ApplyChange(ref documentItem, new Range(0, 0, 0, 0), " ");
    var crashDiagnostics = await diagnosticsReceiver.AwaitNextDiagnosticsAsync(CancellationToken);
    Assert.Single(crashDiagnostics);
    Assert.Contains("internal error", crashDiagnostics[0].Message.String);
    CrashOnLoad = false;
    ApplyChange(ref documentItem, new Range(0, 0, 0, 0), " ");
    var recoveredDiagnostics = await GetLastDiagnostics(documentItem);
    Assert.Empty(recoveredDiagnostics);
  }

  [Fact]
  public async Task PrepareVerificationCrashRecover() {
    var source = @"method Foo() { assert false; }";

    CrashOnPrepareVerification = true;
    var documentItem = CreateTestDocument(source, "PrepareVerificationCrashRecover.dfy");
    client.OpenDocument(documentItem);
    var translationCrashDiagnostics = await diagnosticsReceiver.AwaitNextDiagnosticsAsync(CancellationToken);
    Assert.Single(translationCrashDiagnostics);
    Assert.Contains("internal error", translationCrashDiagnostics[0].Message.String);
    CrashOnPrepareVerification = false;
    ApplyChange(ref documentItem, new Range(0, 0, 0, 0), " ");
    var recoveredDiagnostics = await GetLastDiagnostics(documentItem);
    Assert.Single(recoveredDiagnostics);
    Assert.Contains("not be proved", recoveredDiagnostics[0].Message.String);
  }

  [Fact]
  public async Task HoverAfterLoadCrashOnChangeIsAnsweredFromThePreviousVersion() {
    var documentItem = await CreateOpenAndWaitForResolve("method Foo() { assert true; }", "HoverAfterLoadCrashOnChangeIsAnsweredFromThePreviousVersion.dfy");
    CrashOnLoad = true;
    ApplyChange(ref documentItem, new Range(0, 7, 0, 10), "Fuu");
    var hover = client.RequestHover(new HoverParams { Position = (0, 8), TextDocument = documentItem }, CancellationToken);
    Assert.Contains("method Foo", (await hover.WaitAsync(TimeSpan.FromSeconds(30)))?.Contents.MarkupContent?.Value);
  }

  [Fact]
  public async Task RequestsAfterPrepareVerificationCrashAreAnswered() {
    CrashOnPrepareVerification = true;
    var documentItem = CreateTestDocument("method Foo() { assert false; }", "RequestsAfterPrepareVerificationCrashAreAnswered.dfy");
    client.OpenDocument(documentItem);
    var crashDiagnostics = await diagnosticsReceiver.AwaitNextDiagnosticsAsync(CancellationToken);
    Assert.Contains("internal error", Assert.Single(crashDiagnostics).Message.String);
    var hover = client.RequestHover(new HoverParams { Position = (0, 8), TextDocument = documentItem }, CancellationToken);
    var counterExamples = client.SendRequest(new CounterExampleParams { TextDocument = documentItem.Uri.GetFileSystemPath() }, CancellationToken);
    Assert.Contains("method Foo", (await hover.WaitAsync(TimeSpan.FromSeconds(30)))?.Contents.MarkupContent?.Value);
    Assert.Empty(await counterExamples.WaitAsync(TimeSpan.FromSeconds(30)));
  }

  class CrashingVerifier : IProgramVerifier {
    private readonly ExceptionTests tests;
    private readonly IProgramVerifier verifier;

    public CrashingVerifier(ExceptionTests tests, IProgramVerifier verifier) {
      this.tests = tests;
      this.verifier = verifier;
    }

    public Task<IReadOnlyList<IVerificationTask>> GetVerificationTasksAsync(ExecutionEngine engine,
      ResolutionResult resolution, ModuleDefinition moduleDefinition, CancellationToken cancellationToken) {

      if (tests.CrashOnPrepareVerification) {
        throw new TestException("testing crash");
      }
      return verifier.GetVerificationTasksAsync(engine, resolution, moduleDefinition, cancellationToken);
    }
  }

  class TestException : Exception {
    public TestException(string? message) : base(message) {
    }
  }

  class CrashingLoader : ITextDocumentLoader {
    private readonly ExceptionTests tests;
    private readonly TextDocumentLoader loader;

    public CrashingLoader(ExceptionTests tests, TextDocumentLoader loader) {
      this.tests = tests;
      this.loader = loader;
    }

    public Task<ProgramParseResult> ParseAsync(Compilation compilation, CancellationToken cancellationToken) {
      return loader.ParseAsync(compilation, cancellationToken);
    }

    public Task<ResolutionResult?> ResolveAsync(Compilation compilation,
      Program program,
      CancellationToken cancellationToken) {
      if (tests.CrashOnLoad) {
        throw new IOException("testing crash");
      }
      return loader.ResolveAsync(compilation, program, cancellationToken);
    }
  }

  public ExceptionTests(ITestOutputHelper output) : base(output) {
  }
}
