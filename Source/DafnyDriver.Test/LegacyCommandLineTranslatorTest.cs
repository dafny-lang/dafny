using System.CommandLine;
using DafnyCore;
using Dafny;
using Dafny.Compilers;

namespace DafnyDriver.Test;

public class LegacyCommandLineTranslatorTest {

  private const string VerifyDefaults =
    "--allow-axioms --allow-warnings --relax-definite-assignment --verification-time-limit 0 --cores 1 " +
    "--show-snippets:false --verbose";
  private const string UnverifiedDefaults =
    "--allow-axioms --allow-warnings --relax-definite-assignment --show-snippets:false --verbose";

  private static LegacyCommandLineTranslator.Equivalent Equivalent(params string[] arguments) {
    return Assert.IsType<LegacyCommandLineTranslator.Equivalent>(LegacyCommandLineTranslator.Translate(arguments));
  }

  private static string Translate(params string[] arguments) {
    return string.Join(" ; ", Equivalent(arguments).Commands.Select(c => string.Join(" ", c)));
  }

  [Fact]
  public void GivenValuesReplaceTheLegacyDefaults() {
    // Vim's ALE linter.
    Assert.Equal("verify f.dfy --allow-axioms --allow-warnings --relax-definite-assignment --cores 1 " +
                 "--show-snippets:false --verbose --verification-time-limit 10",
      Translate("f.dfy", "/compile:0", "/timeLimit:10"));
    // The defaults that the lit harness passed to the legacy CLI.
    Assert.Equal("verify f.dfy --allow-axioms --allow-warnings --relax-definite-assignment --cores 2 " +
                 "--use-basename-for-filename --resource-limit 50000000 --verification-time-limit 300 " +
                 "--show-snippets:false",
      Translate("/vcsCores:2", "/useBaseNameForFileName", "/compileVerbose:0", "/rlimit:50000000",
        "/timeLimit:300", "/allowAxioms:1", "/showSnippets:0", "/compile:0", "f.dfy"));
  }

  [Fact]
  public void NoVerifyIsADryRun() {
    // DafnyBench's parse check.
    Assert.Equal($"verify f.dfy {UnverifiedDefaults} --dry-run --allow-deprecation",
      Translate("/compile:0", "/noVerify", "/deprecation:0", "f.dfy"));
    Assert.Equal(["/compile:3 compiles nothing together with /noVerify"],
      Equivalent("/compile:3", "/noVerify", "f.dfy").Notes);
    Assert.Empty(Equivalent("/noVerify", "f.dfy").Notes);
  }

  [Fact]
  public void CompileModesMapToCommands() {
    Assert.Equal($"build f.dfy {VerifyDefaults}", Translate("f.dfy"));
    // The legacy CLI kept the Java sources.
    Assert.Equal($"build f.dfy {VerifyDefaults} --target java --spill-translation --unicode-char:false",
      Translate("/compile:1", "/compileTarget:java", "/unicodeChar:0", "f.dfy"));
    Assert.Equal($"run f.dfy {VerifyDefaults} -- a -b", Translate("/compile:3", "f.dfy", "--args", "a", "-b"));
    Assert.Equal($"run f.dfy --input g.dfy {VerifyDefaults}", Translate("/compile:3", "f.dfy", "g.dfy"));
    Assert.Equal($"test f.dfy {VerifyDefaults}", Translate("/compile:3", "/runAllTests:1", "f.dfy"));
    Assert.Equal($"translate py f.dfy {VerifyDefaults} --include-runtime",
      Translate("/compile:0", "/spillTargetCode:2", "/compileTarget:py", "f.dfy"));
    // Target-language files go to the commands that compile.
    Assert.Equal($"build f.dfy x.cs {VerifyDefaults}", Translate("f.dfy", "x.cs"));
    Assert.Contains("'dafny verify' does not use the target-language files x.cs",
      Equivalent("/compile:0", "f.dfy", "x.cs").Notes);
    Assert.Equal($"verify f.dfyi {VerifyDefaults}", Translate("/compile:0", "f.dfyi"));
  }

  [Fact]
  public void AValueCanFollowItsOptionAsTheNextArgument() {
    Assert.Equal($"build f.dfy {VerifyDefaults} --target java --spill-translation", Translate("f.dfy", "/compileTarget", "java"));
    Assert.Equal($"verify f.dfy {VerifyDefaults} --solver-option O:smt.qi.eager_threshold=50",
      Translate("/compile", "0", "/proverOpt", "O:smt.qi.eager_threshold=50", "f.dfy"));
    // A Boogie option without a new spelling takes its value the same way; a Boogie flag does not.
    Assert.Equal($"verify f.dfy {VerifyDefaults} --boogie=/randomSeed:5 --boogie=/trace",
      Translate("/compile:0", "/randomSeed", "5", "/trace", "f.dfy"));
  }

  [Fact]
  public void ModesThatIgnoreVerificationFailuresRunTwoCommands() {
    Assert.Equal($"verify f.dfy {VerifyDefaults} ; run f.dfy {UnverifiedDefaults} --no-verify",
      Translate("/compile:4", "f.dfy"));
    Assert.Equal($"verify f.dfy {VerifyDefaults} ; translate java f.dfy {UnverifiedDefaults} --include-runtime --no-verify",
      Translate("/compileTarget:java", "/spillTargetCode:3", "/compile:0", "f.dfy"));
    Assert.Equal($"verify f.dfy {VerifyDefaults} ; build f.dfy {UnverifiedDefaults} --no-verify", Translate("/compile:2", "f.dfy"));
    // /spillTargetCode:3 writes the target code even if verification fails.
    Assert.Equal($"build f.dfy {VerifyDefaults} --spill-translation ; translate cs f.dfy {UnverifiedDefaults} " +
                 "--include-runtime --no-verify", Translate("/spillTargetCode:3", "f.dfy"));
    // With /noVerify they need only one.
    Assert.Equal($"run f.dfy {UnverifiedDefaults} --no-verify", Translate("/compile:4", "/noVerify", "f.dfy"));
  }

  [Fact]
  public void BoogieOptionsGoThroughBoogieAndRemovedOptionsGetANote() {
    var equivalent = Equivalent("/compile:0", "/arith:5", "/trace", "/tracePOs", "/definiteAssignment:2", "f.dfy");
    Assert.Equal($"verify f.dfy {VerifyDefaults} --boogie=/trace", string.Join(" ", equivalent.Commands.Single()));
    Assert.Contains("/arith:5 was removed: the command-based CLI has no equivalent", equivalent.Notes);
    Assert.Contains("/tracePOs is dropped: 'dafny verify' does not support it, unlike 'dafny build', 'run', 'test' " +
                    "and 'translate'", equivalent.Notes);
    Assert.Contains(equivalent.Notes, note => note.StartsWith("/definiteAssignment:2 was removed: the levels are"));
    Assert.Contains(equivalent.Notes, note => note.StartsWith("'dafny verify' prints less for /trace; --progress Batch"));
    Assert.Contains("/enhancedErrorMessages:0 was removed: the command-based CLI has no equivalent",
      Equivalent("/compile:0", "/enhancedErrorMessages:0", "f.dfy").Notes);
    Assert.Equal($"build f.dfy {VerifyDefaults} --boogie=/tracePOs", Translate("/tracePOs", "f.dfy"));
    Assert.Equal($"verify f.dfy {VerifyDefaults} --solver-plugin p.dll", Translate("/compile:0", "/proverDll:p.dll", "f.dfy"));
    Assert.Contains("/Main:M.Main is dropped: 'dafny build' has no option for it", Equivalent("/Main:M.Main", "f.dfy").Notes);
    // An option that one half of a two-step mode takes is not dropped; one that neither takes is, by the second.
    Assert.Empty(Equivalent("/compile:4", "/Main:M.Main", "f.dfy").Notes);
    Assert.Equal(["/Main:M.Main is dropped: 'dafny translate' has no option for it"],
      Equivalent("/compile:0", "/spillTargetCode:3", "/Main:M.Main", "f.dfy").Notes);
    // The translation that /spillTargetCode:3 adds needs the option too.
    Assert.Equal(["/Main:M.Main is dropped: 'dafny translate' has no option for it"],
      Equivalent("/compile:3", "/spillTargetCode:3", "/Main:M.Main", "f.dfy").Notes);
  }

  [Fact]
  public void StandardInputNeedsNoInputFile() {
    Assert.Equal($"verify {VerifyDefaults} --stdin", Translate("/compile:0", "/stdin"));
    Assert.Equal($"verify {VerifyDefaults} --stdin", Translate("/compile:0", "--stdin"));
    Assert.Equal(["'dafny run' reads the program from a file, not from standard input"],
      Equivalent("/compile:4", "/stdin").Notes);
    Assert.Equal(["both commands read the program from standard input"], Equivalent("/compile:2", "/stdin").Notes);
    Assert.Equal(["both commands read the program from standard input"],
      Equivalent("/compile:4", "/stdin", "f.dfy").Notes);
  }

  [Fact]
  public void PrintIncludesOnlyParses() {
    const string resolveDefaults = "--allow-axioms --allow-warnings --show-snippets:false --verbose";
    Assert.Equal($"resolve f.dfy {resolveDefaults} --print-includes Immediate",
      Translate("/printIncludes:Immediate", "/noResolve", "f.dfy"));
    Assert.Contains(Equivalent("/printIncludes:Transitive", "f.dfy").Notes,
      note => note.StartsWith("--print-includes only parses the program, so unlike /printIncludes:Transitive"));
    Assert.Empty(Equivalent("/printIncludes:Immediate", "/noResolve", "f.dfy").Notes);
    Assert.Empty(Equivalent("/printIncludes:Transitive", "-noTypecheck", "f.dfy").Notes);
  }

  [Fact]
  public void UnknownOptionsAndFilesFail() {
    var unknown = Assert.IsType<LegacyCommandLineTranslator.Failure>(
      LegacyCommandLineTranslator.Translate(["-xyz", "f.dfy"]));
    Assert.Contains("'xyz' is neither a recognized option", unknown.Message);
    var extension = Assert.IsType<LegacyCommandLineTranslator.Failure>(
      LegacyCommandLineTranslator.Translate(["f.d"]));
    Assert.Contains("Filename extension '.d' is not supported", extension.Message);
    var otherTarget = Assert.IsType<LegacyCommandLineTranslator.Failure>(
      LegacyCommandLineTranslator.Translate(["/compileTarget:java", "f.dfy", "x.cs"]));
    Assert.Contains("Filename extension '.cs' is not supported. Input files must be Dafny programs (.dfy) or " +
                    "supported auxiliary files (.java)", otherTarget.Message);
    foreach (var option in new[] { "/compile", "/randomSeed" }) {
      var missing = Assert.IsType<LegacyCommandLineTranslator.Failure>(
        LegacyCommandLineTranslator.Translate(["f.dfy", option]));
      Assert.Contains($"\"{option}\" expects 1 argument", missing.Message);
    }
    var value = Assert.IsType<LegacyCommandLineTranslator.Failure>(
      LegacyCommandLineTranslator.Translate(["/compile:0", "/randomSeed:1.5", "f.dfy"]));
    Assert.Contains("Invalid argument \"1.5\" to option randomSeed", value.Message);
    var format = Assert.IsType<LegacyCommandLineTranslator.Failure>(
      LegacyCommandLineTranslator.Translate(["/compile:0", "/diagnosticsFormat:xml", "f.dfy"]));
    Assert.Contains("Invalid argument \"xml\" to option diagnosticsFormat", format.Message);
  }

  [Fact]
  public void TranslatingOpensNoFiles() {
    var file = Path.GetTempFileName();
    try {
      File.WriteAllText(file, "kept");
      Translate("/compile:0", $"/xml:{file}", $"/printModelToFile:{file}", "f.dfy");
      Assert.Equal("kept", File.ReadAllText(file));
    }
    finally {
      File.Delete(file);
    }
  }

  /// <summary>
  /// The options, Dafny's and Boogie's, that <c>dafny /help</c> documented before the legacy CLI was removed.
  /// </summary>
  private static readonly string[] DocumentedLegacyOptions = [
    "allowAxioms", "alwaysAssumeFreeLoopInvariants", "arith", "attrHelp", "autoReqPrint", "autoTriggers", "break",
    "checkInfer", "civlDesugaredFile", "coalesceBlocks", "compile", "compileTarget", "compileVerbose",
    "contractInfer", "coverage", "dafnyVerify", "defaultFunctionOpacity", "definiteAssignment", "deprecation",
    "diagnosticsFormat", "disableScopes", "dprelude", "emitDebugInformation", "emitUncompilableCode",
    "enhancedErrorMessages", "env", "errorLimit", "errorTrace", "extractCounterexample", "extractLoops",
    "forceBplErrors", "freeVarLambdaLifting", "funcCallGraph", "functionSyntax", "help", "induction",
    "inductionHeuristic", "infer", "inferModifies", "inline", "instrumentInfer", "keepQuantifier", "kInductionDepth",
    "lib", "library", "liveVariableAnalysis", "logPrefix", "loopUnroll", "Main", "mv", "noAutoReq", "noCheating",
    "noExterns", "noIncludes", "noNLarith", "noProc", "noResolve", "normalizeDeclarationOrder", "normalizeNames",
    "noTypecheck", "noVerify", "optimize", "optimizeErasableDatatypeWrapper", "optimizeResolution", "out",
    "overlookTypeErrors", "pmtrace", "pretty", "print", "printCFG", "printDesugared", "printIncludes",
    "printInlined", "printInstrumented", "printLambdaLifting", "printMeasureDesugaring", "printModel",
    "printModelToFile", "printPassive", "printPruned", "printTooltips", "printUnstructured",
    "printVerifiedProceduresCount", "printWithUniqueIds", "proc", "proverDll", "proverHelp", "proverLog",
    "proverLogAppend", "proverOpt", "proverWarnings", "prune", "quantifierSyntax", "quiet", "randomizeVcIterations",
    "randomSeed", "readsClausesOnMethods", "recursionBound", "reflectAdd", "relaxFocus", "removeEmptyBlocks",
    "restartProver", "rewriteFocalPredicates", "rlimit", "runAllTests", "separateModuleOutput", "showSnippets",
    "silent", "smoke", "smokeTimeout", "soundLoopUnrolling", "spillTargetCode", "standardLibraries", "stats",
    "stdin", "subsumption", "testContracts", "timeLimit", "trace", "traceCaching", "tracePOs", "traceTimes",
    "traceverify", "trackPrintEffects", "trackVerificationCoverage", "trustInvariants", "trustLayersDownto",
    "trustLayersUpto", "trustMoverTypes", "trustNoninterference", "trustRefinement", "typeEncoding",
    "useArrayAxioms", "useBaseNameForFileName", "useRuntimeLib", "vcBrackets", "vcsAssumeMult", "vcsCores",
    "vcsDumpSplits", "vcsFinalAssertTimeout", "vcsKeepGoingTimeout", "vcsLoad", "vcsMaxCost",
    "vcsMaxKeepGoingSplits", "vcsMaxSplits", "vcsPathCostMult", "vcsPathJoinMult", "vcsPathSplitMult",
    "vcsSplitOnEveryAssert", "verificationLogger", "verifyAllModules", "verifySeparately", "verifySnapshots",
    "version", "view", "wait", "warningsAsErrors", "warnMissingConstructorParenthesis", "warnShadowing",
    "warnVacuousProofs", "xml"
  ];

  [Fact]
  public void EveryDocumentedLegacyOptionIsHandled() {
    var unhandled = DocumentedLegacyOptions.Where(name => !LegacyCommandLineTranslator.Handles("/" + name)).ToList();
    Assert.True(unhandled.Count == 0, "not handled: " + string.Join(", ", unhandled));
  }

  [Fact]
  public void OptionsOfTheCommandBasedCliCanBeMixedIn() {
    Assert.Equal($"verify f.dfy {VerifyDefaults} --function-syntax 3 --solver-log x.smt2",
      Translate("/compile:0", "--function-syntax:3", "--solver-log", "x.smt2", "f.dfy"));
    Assert.Contains("--boogie=/randomSeed:3 /trace",
      Equivalent("/compile:0", "--boogie", "/randomSeed:3 /trace", "f.dfy").Commands.Single());
    // A target also picks the translator and the target-language files, as /compileTarget does.
    Assert.Equal($"build f.dfy x.java {VerifyDefaults} --target java --spill-translation ; translate java f.dfy x.java " +
                 $"{UnverifiedDefaults} --include-runtime --no-verify",
      Translate("/spillTargetCode:3", "--target", "java", "/compileTarget:py", "f.dfy", "x.java"));
    // They win over the flags that keep the legacy defaults, and replace the ones that they cannot be combined with.
    Assert.Equal("verify f.dfy --allow-warnings --relax-definite-assignment --verification-time-limit 0 --cores 1 " +
                 "--show-snippets:false --verbose --allow-axioms:false",
      Translate("/compile:0", "--allow-axioms", "false", "f.dfy"));
    Assert.Equal("verify f.dfy --allow-axioms --verification-time-limit 0 --cores 1 --show-snippets:false --verbose " +
                 "--enforce-determinism --warn-as-errors",
      Translate("/compile:0", "--enforce-determinism", "--warn-as-errors", "f.dfy"));
    Assert.Equal($"verify f.dfy {VerifyDefaults} --enforce-determinism:False",
      Translate("/compile:0", "--enforce-determinism", "False", "f.dfy"));
    var notForVerify = Assert.IsType<LegacyCommandLineTranslator.Failure>(
      LegacyCommandLineTranslator.Translate(["/compile:0", "--output", "x", "f.dfy"]));
    Assert.Contains("--output x is not an option of 'dafny verify'", notForVerify.Message);
    var unknown = Assert.IsType<LegacyCommandLineTranslator.Failure>(
      LegacyCommandLineTranslator.Translate(["/compile:0", "--no-such-option", "f.dfy"]));
    Assert.Contains("'--no-such-option' is neither a recognized option", unknown.Message);
  }

  [Fact]
  public void HelpPrintsTheReplacementsAndBoogiesOptions() {
    var help = Assert.IsType<LegacyCommandLineTranslator.Info>(LegacyCommandLineTranslator.Translate(["/help"])).Text;
    Assert.Contains("/timeLimit:<value>", help);
    Assert.Contains("--verification-time-limit <seconds>", help);
    Assert.Contains("/arith:<value>", help);
    Assert.Contains("removed: the command-based CLI has no equivalent", help);
    Assert.Contains("1: --manual-lemma-induction; 4: the default; 0, 2 and 3: removed", help);
    Assert.Contains("Flags that keep the legacy defaults: --allow-axioms --allow-warnings", help);
    Assert.Contains("---- Boogie options", help);
  }

  private static DafnyOptions LegacyOptions(IEnumerable<string> arguments) {
    var options = new DafnyOptions(TextReader.Null, TextWriter.Null, TextWriter.Null);
    Assert.True(options.Parse(arguments.ToArray()), "the legacy parser rejected " + string.Join(" ", arguments));
    return options;
  }

  /// <summary>
  /// The options that the first translated command line sets, through the command's real option bindings, without
  /// running the command.
  /// </summary>
  private static async Task<DafnyOptions> TranslatedOptions(IReadOnlyList<string> legacyArguments, int command = 0) {
    var arguments = Equivalent(legacyArguments.ToArray()).Commands[command];
    var target = DafnyNewCli.RootCommand.Subcommands.First(c => c.Name == arguments[0]);
    var skip = 1;
    if (target.Name == "translate") {
      target = target.Subcommands.First(c => c.Name == arguments[1]);
      skip = 2;
    }
    var capture = new Command(target.Name);
    foreach (var argument in target.Arguments) {
      capture.Add(argument);
    }
    foreach (var option in target.Options) {
      capture.Add(option);
    }
    DafnyOptions? captured = null;
    DafnyNewCli.SetHandlerUsingDafnyOptionsContinuation(capture, (options, _) => {
      captured = options;
      return Task.FromResult(0);
    });
    var output = new StringWriter();
    await DafnyNewCli.Execute(new RootCommand { capture }, TextReader.Null, output, output,
      arguments.Skip(skip).Prepend(target.Name).ToList());
    Assert.True(captured != null, $"{string.Join(" ", arguments)}: {output}");
    return captured!;
  }

  private static object? Show(object? value) {
    return value is System.Collections.IEnumerable list and not string
      ? string.Join(",", list.Cast<object>().Select(e => e is FileInfo f ? f.FullName : e.ToString()))
      : value is FileInfo file ? file.FullName : value;
  }

  /// <summary>
  /// For each legacy option, the translated command line sets what the legacy parser sets. Together with the legacy
  /// defaults, this checks the translation against the parser that it replaces.
  /// </summary>
  [Fact]
  public async Task TheTranslationSetsWhatTheLegacyParserSets() {
    var directory = Directory.CreateTempSubdirectory();
    try {
      await CompareWithTheLegacyParser(directory);
    }
    finally {
      directory.Delete(true);
    }
  }

  private static async Task CompareWithTheLegacyParser(DirectoryInfo directory) {
    var file = Path.Combine(directory.FullName, "f.dfy");
    var library = Path.Combine(directory.FullName, "lib.dfy");
    await File.WriteAllTextAsync(file, "method M() { }\n");
    await File.WriteAllTextAsync(library, "module L { }\n");
    string Inside(string name) => Path.Combine(directory.FullName, name);

    var defaults = new (string, Func<DafnyOptions, object?>)[] {
      ("TimeLimit", o => o.TimeLimit), ("VcsCores", o => o.VcsCores), ("ResourceLimit", o => o.ResourceLimit),
      ("ErrorLimit", o => o.ErrorLimit), ("DefiniteAssignmentLevel", o => o.DefiniteAssignmentLevel),
      ("ForbidNondeterminism", o => o.ForbidNondeterminism), ("Verbose", o => o.Verbose),
      ("FailOnWarnings", o => o.FailOnWarnings),
      ("DeprecationNoise", o => o.DeprecationNoise), ("FunctionSyntax", o => o.FunctionSyntax),
      ("QuantifierSyntax", o => o.QuantifierSyntax), ("AutoTriggers", o => o.AutoTriggers),
      ("Induction", o => o.Induction), ("DisableNLarith", o => o.DisableNLarith),
      ("VerifyAllModules", o => o.VerifyAllModules), ("WarnShadowing", o => o.WarnShadowing),
      ("EnforcePrintEffects", o => o.EnforcePrintEffects), ("PrintTooltips", o => o.PrintTooltips),
      ("VcsSplitOnEveryAssert", o => o.VcsSplitOnEveryAssert), ("UseBaseNameForFileName", o => o.UseBaseNameForFileName),
      ("DiagnosticsFormat", o => o.DiagnosticsFormat), ("TestContracts", o => o.TestContracts),
      ("ExtractCounterexample", o => o.ExtractCounterexample), ("ShowSnippets", o => o.Get(Snippets.ShowSnippets)),
      ("AllowAxioms", o => o.Get(CommonOptionBag.AllowAxioms)),
      ("UnicodeCharacters", o => o.Get(CommonOptionBag.UnicodeCharacters)),
      ("TypeSystemRefresh", o => o.Get(CommonOptionBag.TypeSystemRefresh)),
      ("GeneralTraits", o => o.Get(CommonOptionBag.GeneralTraits)),
      ("GeneralNewtypes", o => o.Get(CommonOptionBag.GeneralNewtypes)),
    };
    var cases = new List<(string[] Legacy, string Field, Func<DafnyOptions, object?> Read)>();
    foreach (var (field, read) in defaults) {
      cases.Add((["/compile:0", file], "default " + field, read));
    }
    void Verify(string option, Func<DafnyOptions, object?> read) => cases.Add((["/compile:0", option, file], option, read));
    void Build(string option, Func<DafnyOptions, object?> read) => cases.Add(([option, file], option, read));

    Verify("/timeLimit:7", o => o.TimeLimit);
    Verify("/vcsCores:3", o => o.VcsCores);
    Verify("/vcsLoad:2", o => o.VcsCores);
    Verify("/rlimit:1234", o => o.ResourceLimit);
    Verify("/errorLimit:2", o => o.ErrorLimit);
    Verify("/vcsSplitOnEveryAssert", o => o.VcsSplitOnEveryAssert);
    Verify("/proverOpt:O:smt.qi.eager_threshold=50", o => o.ProverOptions.Contains("O:smt.qi.eager_threshold=50"));
    Verify($"/proverLog:{Inside("p.smt2")}", o => o.ProverLogFilePath);
    Verify("/useBaseNameForFileName", o => o.UseBaseNameForFileName);
    Verify("/printTooltips", o => o.PrintTooltips);
    Verify("/trackPrintEffects:1", o => o.EnforcePrintEffects);
    Verify("/warnShadowing", o => o.WarnShadowing);
    Verify("/verifyAllModules", o => o.VerifyAllModules);
    Verify("/emitUncompilableCode", o => o.Get(CommonOptionBag.EmitUncompilableCode));
    Verify("/functionSyntax:3", o => o.FunctionSyntax);
    Verify("/quantifierSyntax:3", o => o.QuantifierSyntax);
    Verify("/warnMissingConstructorParentheses", o => o.DisallowConstructorCaseWithoutParentheses);
    Verify("/autoTriggers:0", o => o.AutoTriggers);
    Verify("/noNLarith", o => o.DisableNLarith);
    Verify("/induction:1", o => o.Induction);
    Verify("/stdin", o => o.UseStdin);
    Verify("/extractCounterexample", o => o.ExtractCounterexample);
    Verify("/showProofObligationExpressions", o => o.ShowProofObligationExpressions);
    Verify("/diagnosticsFormat:json", o => o.DiagnosticsFormat);
    // The translation uses --enforce-determinism, which sets level 4 and forbids nondeterminism. The readers of the
    // level (BoogieGenerator.DefiniteAssignment.cs, BoogieGenerator.TrAssignment.cs) treat that like level 3.
    Verify("/definiteAssignment:3", o => (o.DefiniteAssignmentLevel == 3 || o.DefiniteAssignmentLevel == 4 && o.ForbidNondeterminism,
      o.ForbidNondeterminism));
    Verify("/definiteAssignment:4", o => o.DefiniteAssignmentLevel);
    Verify("/deprecation:0", o => o.DeprecationNoise);
    Verify("/allowAxioms:0", o => o.Get(CommonOptionBag.AllowAxioms));
    Verify("/readsClausesOnMethods:1", o => o.Get(MethodOrConstructor.ReadsClausesOnMethods));
    Verify("/optimizeErasableDatatypeWrapper:0", o => o.Get(CommonOptionBag.OptimizeErasableDatatypeWrapper));
    Verify("/unicodeChar:0", o => o.Get(CommonOptionBag.UnicodeCharacters));
    Verify("/typeSystemRefresh:0", o => o.Get(CommonOptionBag.TypeSystemRefresh));
    Verify("/generalTraits:legacy", o => o.Get(CommonOptionBag.GeneralTraits));
    Verify("/generalNewtypes:0", o => o.Get(CommonOptionBag.GeneralNewtypes));
    Verify("/titrace:1", o => o.Get(CommonOptionBag.TypeInferenceDebug));
    Verify("/ntitrace:1", o => o.Get(CommonOptionBag.NewTypeInferenceDebug));
    Verify($"/dprint:{Inside("d.dfy")}", o => o.DafnyPrintFile);
    Verify($"/rprint:{Inside("r.dfy")}", o => o.DafnyPrintResolvedFile);
    Verify($"/print:{Inside("b.bpl")}", o => o.PrintFile);
    Verify($"/printPassive:{Inside("p.bpl")}", o => o.PrintPassiveFile);
    Verify($"/printSplit:{Inside("s.bpl")}", o => o.PrintSplitFile);
    Verify("/printMode:NoGhost", o => o.Get(Printer.PrintMode));
    Verify("/printMode:DllEmbed", o => o.Get(Printer.PrintMode));
    Verify("/defaultFunctionOpacity:opaque", o => o.Get(CommonOptionBag.DefaultFunctionOpacity));
    Verify("/warnContradictoryAssumptions", o => o.Get(CommonOptionBag.WarnContradictoryAssumptions));
    Verify("/warnRedundantAssumptions", o => o.Get(CommonOptionBag.WarnRedundantAssumptions));
    Verify("/suggestProofRefactoring", o => o.Get(CommonOptionBag.SuggestProofRefactoring));
    Verify("/showSnippets:1", o => o.Get(Snippets.ShowSnippets));
    Verify("/compileVerbose:0", o => o.Verbose);
    Verify("/warningsAsErrors", o => o.FailOnWarnings);
    Verify($"/library:{library}", o => o.Get(CommonOptionBag.Libraries));
    Verify("/standardLibraries:1", o => o.Get(CommonOptionBag.UseStandardLibraries));
    // --boogie splits its value at spaces and removes quotes.
    Verify("/proc:'a \"b", o => o.ProcsToCheck);
    Build("/compileTarget:java", o => o.Get(CommonOptionBag.Target));
    Build("/useRuntimeLib", o => o.IncludeRuntime);
    Build($"/out:{Inside("o.dll")}", o => o.Get(CommonOptionBag.Output));
    Build("/spillTargetCode:1", o => o.SpillTargetCode);
    // Options that only compilation uses, on commands that compile.
    Build("/testContracts:Externs", o => o.TestContracts);
    Build("/legacyModuleNames:1", o => o.Get(ModuleDefinition.LegacyModuleNames));
    Build("/compileSuffix:1", o => o.Get(CommonOptionBag.AddCompileSuffix));
    void Translation(string option, Func<DafnyOptions, object?> read, string target = "cs") =>
      cases.Add((["/compile:0", "/spillTargetCode:2", $"/compileTarget:{target}", option, file], option, read));
    Translation("/legacyDataConstructors:1", o => o.Get(JavaBackend.LegacyDataConstructors), "java");
    Translation("/runAllTests:1", o => o.Get(RunAllTestsMainMethod.IncludeTestRunner));
    cases.Add((["/compile:3", "/Main:M.Main", file], "/Main:M.Main", o => o.MainMethod));
    cases.Add((["/dafnyVerify:0", "/definiteAssignment:3", file], "/dafnyVerify:0 /definiteAssignment:3",
      o => (o.DefiniteAssignmentLevel == 3 || o.DefiniteAssignmentLevel == 4 && o.ForbidNondeterminism,
        o.ForbidNondeterminism)));
    cases.Add((["/printIncludes:Transitive", "/noResolve", file], "/printIncludes:Transitive", o => o.PrintIncludesMode));

    var mismatches = new List<string>();
    foreach (var (legacy, field, read) in cases) {
      var expected = Show(read(LegacyOptions(legacy)));
      var actual = Show(read(await TranslatedOptions(legacy)));
      if (!Equals(expected, actual)) {
        mismatches.Add($"{field}: legacy {expected}, translated {actual}");
      }
      // A case that sets the default checks nothing.
      if (legacy.Contains(field) && Equals(expected, Show(read(LegacyOptions(legacy.Where(a => a != field)))))) {
        mismatches.Add($"{field}: sets the default");
      }
    }
    // The second command of a two-step mode, which skips verification.
    foreach (var (legacy, field, read) in new (string[], string, Func<DafnyOptions, object?>)[] {
      (["/compile:4", "/definiteAssignment:3", file], "/definiteAssignment:3", o => o.ForbidNondeterminism),
      (["/compile:4", "/Main:M.Main", file], "/Main:M.Main", o => o.MainMethod),
      (["/compile:2", "/allowAxioms:0", file], "/allowAxioms:0", o => o.Get(CommonOptionBag.AllowAxioms))
    }) {
      var expected = Show(read(LegacyOptions(legacy)));
      var actual = Show(read(await TranslatedOptions(legacy, command: 1)));
      if (!Equals(expected, actual)) {
        mismatches.Add($"{field}, second command: legacy {expected}, translated {actual}");
      }
    }
    Assert.True(mismatches.Count == 0, string.Join("\n", mismatches));
  }

  [Fact]
  public async Task TheEntryPointPrintsTheEquivalentCommand() {
    var output = new StringWriter();
    var exitCode = await DafnyBackwardsCompatibleCli.MainWithWriters(output, output, TextReader.Null,
      ["/compile:0", "/noVerify", "/arith:5", "f dir/it's.dfy"]);

    Assert.Equal(1, exitCode);
    // Quoted for the platform's shell.
    var quoted = OperatingSystem.IsWindows() ? "\"f dir/it's.dfy\"" : @"'f dir/it'\''s.dfy'";
    Assert.Equal(string.Join("\n",
      "*** Error: The legacy command-line interface was removed. The equivalent command is:",
      $"  dafny verify {quoted} {UnverifiedDefaults} --dry-run",
      "Note: /arith:5 was removed: the command-based CLI has no equivalent",
      "Run 'dafny /help' to see the replacements of all legacy options.", ""), output.ToString().ReplaceLineEndings("\n"));
  }

  [Fact]
  public async Task TheEntryPointPrintsBothCommandsOfATwoStepMode() {
    var output = new StringWriter();
    Assert.Equal(1, await DafnyBackwardsCompatibleCli.MainWithWriters(output, output, TextReader.Null, ["/compile:4", "f.dfy"]));
    Assert.Contains(string.Join("\n",
      "The equivalent commands, which run one after the other, are:",
      $"  dafny verify f.dfy {VerifyDefaults}",
      $"  dafny run f.dfy {UnverifiedDefaults} --no-verify", ""), output.ToString().ReplaceLineEndings("\n"));
  }

  [Theory]
  [InlineData("/version", @"^dafny \d+\.\d+\.\d+\.\d+\s*$")]
  [InlineData("-version", @"^dafny \d+\.\d+\.\d+\.\d+\s*$")]
  [InlineData("/help", @"^The legacy command-line interface was removed")]
  [InlineData("-?", @"^The legacy command-line interface was removed")]
  [InlineData("/attrHelp", @"^Dafny's attributes are documented at https://")]
  [InlineData("/proverHelp", @"^\s*Generic prover options")]
  public async Task TheVersionAndHelpRequestsStillAnswer(string request, string pattern) {
    var output = new StringWriter();
    Assert.Equal(0, await DafnyBackwardsCompatibleCli.MainWithWriters(output, output, TextReader.Null, [request]));
    Assert.Matches(pattern, output.ToString());
  }

  [Fact]
  public async Task AFirstArgumentThatIsNeitherACommandNorAnOptionNorAFileFails() {
    var output = new StringWriter();
    Assert.Equal(1, await DafnyBackwardsCompatibleCli.MainWithWriters(output, output, TextReader.Null, ["zzzz", "f.dfy"]));
    Assert.Contains("The first input must be a command", output.ToString());
  }
}
