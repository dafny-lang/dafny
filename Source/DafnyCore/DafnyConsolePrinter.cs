#nullable disable
using System;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using DafnyCore;
using Microsoft.Boogie;
using VC;

namespace Dafny;

using Boogie = Microsoft.Boogie;

public record AssertCmdPartialCopy(Boogie.IToken Tok, string Description, string Id);
public record VerificationRunResultPartialCopy(
  int VCNum,
  DateTime StartTime,
  TimeSpan RunTime,
  SolverOutcome Outcome,
  List<AssertCmdPartialCopy> Asserts,
  IEnumerable<TrackedNodeComponent> CoveredElements,
  IEnumerable<Axiom> AvailableAxioms,
  int ResourceCount);

public class DafnyConsolePrinter : ConsolePrinter {
  public new DafnyOptions Options {
    get => options;
    set {
      base.Options = value;
      options = value;
    }
  }

  private DafnyOptions options;

  public record ImplementationLogEntry(string Name, Boogie.IToken Tok);
  public record VerificationResultLogEntry(
    VcOutcome Outcome,
    TimeSpan RunTime,
    List<VerificationRunResultPartialCopy> VCResults,
    List<Counterexample> Counterexamples) {
    public long ResourceCount => VCResults.Sum(r => (long)r.ResourceCount);
  }
  public record ConsoleLogEntry(ImplementationLogEntry Implementation, VerificationResultLogEntry Result);

  public static VerificationResultLogEntry DistillVerificationResult(ImplementationRunResult verificationResult) {
    return new VerificationResultLogEntry(
      verificationResult.VcOutcome, verificationResult.End - verificationResult.Start,
      verificationResult.RunResults.Select(DistillVCResult).ToList(), verificationResult.Errors);
  }

  public static VerificationRunResultPartialCopy DistillVCResult(VerificationRunResult r) {
    return new VerificationRunResultPartialCopy(r.VcNum, r.StartTime, r.RunTime, r.Outcome,
        r.Asserts.Select(a => new AssertCmdPartialCopy(a.tok, a.Description.SuccessDescription, GetId(a))).ToList(), r.CoveredElements,
        r.DeclarationsAfterPruning.OfType<Axiom>(), r.ResourceCount);

    string GetId(ICarriesAttributes construct) {
      var values = construct.FindAllAttributes("id");
      if (!values.Any()) {
        return "";
      }
      return (string)values.Last().Params.First();
    }
  }

  public ConcurrentBag<ConsoleLogEntry> VerificationResults { get; } = [];

  /// A ConcurrentBag has no order of its own, and a method's well-formedness and body
  /// implementations are both given GetToken(m), so the name is what breaks that tie.
  public IEnumerable<ConsoleLogEntry> OrderedVerificationResults =>
    VerificationResults.OrderBy(entry => (entry.Implementation.Tok.filename,
      entry.Implementation.Tok.line, entry.Implementation.Tok.col, entry.Implementation.Name));

  public override void AdvisoryWriteLine(TextWriter output, string format, params object[] args) {
    if (output == Console.Out) {
      int foregroundColor = (int)Console.ForegroundColor;
      Console.ForegroundColor = ConsoleColor.Yellow;
      output.WriteLine(format, args);
      Console.ForegroundColor = (ConsoleColor)foregroundColor;
    } else {
      output.WriteLine(format, args);
    }
  }



  public DafnyConsolePrinter(DafnyOptions options) {
    Options = options;
  }

  public override void ReportBplError(Boogie.IToken tok, string message, bool error, TextWriter tw, string category = null) {
    if (Options.Verbosity == CoreOptions.VerbosityLevel.Silent) {
      return;
    }

    if (category != null) {
      message = $"{category}: {message}";
    }

    var dafnyToken = BoogieGenerator.ToDafnyToken(tok);
    message = $"{dafnyToken.OriginToString(Options)}: {message}";

    if (error) {
      ErrorWriteLine(tw, message);
    } else {
      tw.WriteLine(message);
    }

    if (Options.Get(Snippets.ShowSnippets)) {
      if (tok is IOrigin dafnyTok) {
        Snippets.WriteSourceCodeSnippet(Options, dafnyTok.ReportingRange, tw);
      } else {
        ErrorWriteLine(tw, "No Dafny location information, so snippet can't be generated.");
      }
    }

    if (tok is NestedOrigin nestedToken) {
      ReportBplError(nestedToken.Inner, "Related location", false, tw);
    }
  }

  public override void ReportEndVerifyImplementation(Implementation implementation, ImplementationRunResult result) {
    // Boogie leaves RunResults null for a check that threw, until boogie-org/boogie#1192,
    // and its /xml writer reads this same result afterwards.
    result.RunResults ??= [];
    var impl = new ImplementationLogEntry(implementation.VerboseName, implementation.tok);
    VerificationResults.Add(new ConsoleLogEntry(impl, DistillVerificationResult(result)));
  }
}