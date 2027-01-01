// Copyright by the contributors to the Dafny Project
// SPDX-License-Identifier: MIT

using System;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.IO;
using System.Linq;
using System.Runtime.Serialization.Json;
using System.Text;
using System.Threading;
using System.Threading.Tasks;
using Microsoft.Boogie;
using DafnyServer;
using Microsoft.Extensions.Logging.Abstractions;
using Bpl = Microsoft.Boogie;

namespace Dafny {

  class DafnyHelper {
    private string? fname;
    private string source;
    private readonly DafnyOptions options;
    private readonly ExecutionEngine engine;
    private string[] args;

    public DafnyHelper(DafnyOptions options, ExecutionEngine engine, string[] args, string? fname, string source) {
      this.options = options;
      this.engine = engine;
      this.args = args;
      this.fname = fname;
      this.source = source;
    }

    private Uri TranscriptUri => new("transcript:///" + fname);

    public async Task<bool> Verify() {
      ServerUtils.ApplyArgs(args, options);
      new ConsoleErrorReporter(options).Deprecated(MessageSource.Project, "", new Token(1, 1) { Uri = TranscriptUri },
        "DafnyServer is deprecated and will be removed in a future release; use the language server, 'dafny server', instead");
      var dafnyProgram = await Parse();
      return dafnyProgram != null && Resolve(dafnyProgram) && Boogie(Translate(dafnyProgram));
    }

    private async Task<Program?> Parse() {
      var uri = TranscriptUri;
      var reporter = new ConsoleErrorReporter(options);
      var fs = new InMemoryFileSystem(ImmutableDictionary<Uri, string>.Empty.Add(uri, source));
      var file = DafnyFile.HandleDafnyFile(fs, reporter, reporter.Options, uri, Token.NoToken, false);
      var parseResult = await new ProgramParser(NullLogger<ProgramParser>.Instance, OnDiskFileSystem.Instance).ParseFiles(fname, new[] { file },
        reporter, CancellationToken.None);

      return reporter.HasErrors ? null : parseResult.Program;
    }

    private bool Resolve(Program dafnyProgram) {
      var resolver = new ProgramResolver(dafnyProgram);
#pragma warning disable VSTHRD002
      resolver.Resolve(CancellationToken.None).Wait();
#pragma warning restore VSTHRD002
      return dafnyProgram.Reporter.Count(ErrorLevel.Error) == 0;
    }

    private List<Tuple<string, Bpl.Program>> Translate(Program dafnyProgram) {
      return BoogieGenerator.Translate(dafnyProgram, dafnyProgram.Reporter,
          new BoogieGenerator.TranslatorFlags(options) { InsertChecksums = true, UniqueIdPrefix = fname }).ToList(); // FIXME how are translation errors reported?
    }

    private bool BoogieOnce(string moduleName, Bpl.Program boogieProgram) {
      if (boogieProgram.Resolve(options) == 0 && boogieProgram.Typecheck(options) == 0) { //FIXME ResolveAndTypecheck?
        engine.EliminateDeadVariables(boogieProgram);
        engine.CollectModifies(boogieProgram);
        engine.CoalesceBlocks(boogieProgram);
        engine.Inline(boogieProgram);

        //NOTE: We could capture errors instead of printing them (pass a delegate instead of null)
        switch (engine.InferAndVerify(options.BaseOutputWriter, boogieProgram, new PipelineStatistics(),
#pragma warning disable VSTHRD002
                  "ServerProgram_" + moduleName, null, DateTime.UtcNow.Ticks.ToString()).Result) {
#pragma warning restore VSTHRD002
          case PipelineOutcome.Done:
          case PipelineOutcome.VerificationCompleted:
            return true;
        }
      }

      return false;
    }

    private bool Boogie(List<Tuple<string, Bpl.Program>> boogiePrograms) {
      var isVerified = true;
      foreach (var boogieProgram in boogiePrograms) {
        isVerified = isVerified && BoogieOnce(boogieProgram.Item1, boogieProgram.Item2);
      }
      return isVerified;
    }

    public async Task Symbols() {
      ServerUtils.ApplyArgs(args, options);
      var dafnyProgram = await Parse();
      if (dafnyProgram != null && Resolve(dafnyProgram)) {
        var symbolTable = new SuperLegacySymbolTable(dafnyProgram);
        var symbols = symbolTable.CalculateSymbols();
        await options.BaseOutputWriter.WriteLineAsync("SYMBOLS_START " + ConvertToJson(symbols) + " SYMBOLS_END");
      } else {
        await options.BaseOutputWriter.WriteLineAsync("SYMBOLS_START [] SYMBOLS_END");
      }
    }

    public async Task CounterExample() {
      ServerUtils.ApplyArgs(args, options);
      var printer = (DafnyConsolePrinter)options.Printer;
      var enhancedErrorMessages = options.EnhancedErrorMessages;
      // Makes Boogie produce models, as /extractCounterexample does
      options.EnhancedErrorMessages = 1;
      try {
        var dafnyProgram = await Parse();
        if (dafnyProgram != null && Resolve(dafnyProgram)) {
          foreach (var boogieProgram in Translate(dafnyProgram)) {
            printer.VerificationResults.Clear();
            BoogieOnce(boogieProgram.Item1, boogieProgram.Item2);
            var models = printer.OrderedVerificationResults
              .Where(entry => entry.Result.Outcome == VC.VcOutcome.Errors)
              .SelectMany(entry => entry.Result.Counterexamples.Order(new CounterexampleComparer()))
              .Select(counterexample => counterexample.Model)
              .OfType<Model>();
            var model = CounterExampleProvider.LoadCounterModel(options, models);
            await options.BaseOutputWriter.WriteLineAsync("COUNTEREXAMPLE_START " + ConvertToJson(model) + " COUNTEREXAMPLE_END");
          }
        }
      } catch (Exception e) {
        await options.BaseOutputWriter.WriteLineAsync("Error collection models: " + e.Message);
      }
      finally {
        options.EnhancedErrorMessages = enhancedErrorMessages;
      }
    }

    public async Task DotGraph() {
      ServerUtils.ApplyArgs(args, options);

      var dafnyProgram = await Parse();
      if (dafnyProgram != null && Resolve(dafnyProgram)) {
        foreach (var boogieProgram in Translate(dafnyProgram)) {
          BoogieOnce(boogieProgram.Item1, boogieProgram.Item2);

          foreach (var impl in boogieProgram.Item2.Implementations) {
            await using var sw = new StreamWriter(fname + impl.Name + ".dot");
            await sw.WriteAsync(boogieProgram.Item2.ProcessLoops(engine.Options, impl).ToDot());
          }
        }
      }
    }

    private static string ConvertToJson<T>(T data) {
      var serializer = new DataContractJsonSerializer(typeof(T));
      using (var ms = new MemoryStream()) {
        serializer.WriteObject(ms, data);
        return Encoding.Default.GetString(ms.ToArray());
      }
    }
  }
}
