#nullable disable
using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.Diagnostics.Contracts;
using System.IO;
using System.Linq;
using System.Threading.Tasks;

namespace Microsoft.Dafny.Compilers;

public class CoverageInstrumenter {
  /// <summary>
  /// The environment variable that names the file the instrumented program writes its tallies to.
  /// </summary>
  public const string TalliesFileVariable = "DAFNY_COVERAGE_TALLIES";

  private readonly SinglePassCodeGenerator codeGenerator;
  private List<(IOrigin, string)>/*?*/ legend;  // non-null implies options.CoverageLegendFile is non-null
  private uint[] tallies = [];

  public CoverageInstrumenter(SinglePassCodeGenerator codeGenerator) {
    this.codeGenerator = codeGenerator;
    if (codeGenerator.Options?.CoverageLegendFile != null
        || codeGenerator.Options?.Get(CommonOptionBag.ExecutionCoverageReport) != null) {
      legend = [];
    }
  }

  public bool IsRecording {
    get => legend != null;
  }

  public void Instrument(IOrigin tok, string description, ConcreteSyntaxTree wr) {
    Contract.Requires(tok != null);
    Contract.Requires(description != null);
    Contract.Requires(wr != null || !IsRecording);
    if (legend != null) {
      wr.Write("DafnyProfiling.CodeCoverage.Record({0})", legend.Count);
      codeGenerator.EndStmt(wr);
      legend.Add((tok, description));
    }
  }

  public void UnusedInstrumentationPoint(IOrigin tok, string description) {
    Contract.Requires(tok != null);
    Contract.Requires(description != null);
    if (legend != null) {
      legend.Add((tok, description));
    }
  }

  public void InstrumentExpr(IOrigin tok, string description, bool resultValue, ConcreteSyntaxTree wr) {
    Contract.Requires(tok != null);
    Contract.Requires(description != null);
    Contract.Requires(wr != null || !IsRecording);
    if (legend != null) {
      // The "Record" call always returns "true", so we negate it to get the value "false"
      wr.Write("{1}DafnyProfiling.CodeCoverage.Record({0})", legend.Count, resultValue ? "" : "!");
      legend.Add((tok, description));
    }
  }

  /// <summary>
  /// Should be called once "n" has reached its final value
  /// </summary>
  public void EmitSetup(ConcreteSyntaxTree wr) {
    Contract.Requires(wr != null);
    if (legend != null) {
      wr.Write("DafnyProfiling.CodeCoverage.Setup({0})", legend.Count);
      codeGenerator.EndStmt(wr);
    }
  }

  public void EmitTearDown(ConcreteSyntaxTree wr) {
    Contract.Requires(wr != null);
    if (legend != null) {
      wr.Write("DafnyProfiling.CodeCoverage.TearDown()");
      codeGenerator.EndStmt(wr);
    }
  }

  public async Task WriteLegendFile() {
    if (codeGenerator.Options?.CoverageLegendFile == null) {
      return;
    }

    var filename = codeGenerator.Options.CoverageLegendFile;
    Contract.Assert(filename != null);
    await using TextWriter wr = filename == "-"
      ? codeGenerator.Options.OutputWriter.StatusWriter()
      : new StreamWriter(new FileStream(Path.GetFullPath(filename), FileMode.Create));
    for (var i = 0; i < legend.Count; i++) {
      var e = legend[i];
      await wr.WriteLineAsync($"{i}: {e.Item1.OriginToString(codeGenerator.Options)}: {e.Item2}");
    }

    legend = null;
  }

  /// <summary>
  /// Runs the instrumented program with a new file to write its tallies to when its Main returns, then reads them and
  /// deletes the file.
  /// </summary>
  public async Task<int> RunCollectingTallies(ProcessStartInfo program, Func<ProcessStartInfo, Task<int>> run) {
    if (codeGenerator.Options?.Get(CommonOptionBag.ExecutionCoverageReport) == null) {
      return await run(program);
    }
    var talliesFile = Path.GetTempFileName();
    program.Environment[TalliesFileVariable] = talliesFile;
    try {
      var exitCode = await run(program);
      tallies = File.ReadLines(talliesFile).Select(uint.Parse).ToArray();
      return exitCode;
    }
    finally {
      try {
        File.Delete(talliesFile);
      } catch (IOException) {
        // On Windows, another process, such as a virus scanner, may still have the file open.
      }
    }
  }

  public void PopulateCoverageReport(CoverageReport coverageReport) {
    var coverageReportDir = codeGenerator.Options?.Get(CommonOptionBag.ExecutionCoverageReport);
    if (coverageReportDir != null) {
      foreach (var ((token, _), tally) in legend.Zip(tallies)) {
        var label = tally == 0 ? CoverageLabel.NotCovered : CoverageLabel.FullyCovered;
        // For now we only identify branches at the line granularity,
        // which matches what `dafny generate-tests ... --coverage-report` does as well.
        var rangeToken = new TokenRange(
          new Token(token.line, 1) { Uri = token.Uri },
          new Token(token.line + 1, 1));
        coverageReport.LabelCode(rangeToken, label);
      }
    }
  }

}
