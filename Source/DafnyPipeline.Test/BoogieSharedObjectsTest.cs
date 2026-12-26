using System;
using System.IO;
using System.Linq;
using System.Threading.Tasks;
using DafnyCore.Test;
using DafnyTestGeneration;
using Microsoft.Dafny;
using Xunit;
using Bpl = Microsoft.Boogie;

namespace DafnyPipeline.Test;

[Collection("Singleton Test Collection - Resolution")]
public class BoogieSharedObjectsTest {
  private readonly TextWriter output;

  public BoogieSharedObjectsTest(ITestOutputHelper output) {
    this.output = new WriterFromOutputHelper(output);
  }

  /// "x in {}" translates to Bpl.Expr.False, and so does the comparison of non-reference trait values in a decreases
  /// check. Printing it sets its token, as Boogie's lambda lifting does.
  [Fact]
  public async Task TranslationNeitherUsesNorSetsTheTokenOfASharedLiteral() {
    var options = DafnyOptions.CreateUsingOldParser(output);
    options.DafnyPrelude = "../../../../../Binaries/DafnyPrelude.bpl";
    var uri = new Uri("untitled:shared.dfy");
    var program = await Utils.Parse(new BatchErrorReporter(options), @"
method Ensures(x: int)
  ensures x in {}
{
}

trait Tr { }

method Decreases(t: Tr, n: nat)
  decreases t, n
{
  if n > 0 {
    Decreases(t, n - 1);
  }
}", false, uri);
    DafnyMain.Resolve(program);
    var token = Bpl.Expr.False.tok;
    try {
      Bpl.Expr.False.Emit(new Bpl.TokenTextWriter(new StringWriter(), true, options), 0, false);
      var postconditions = BoogieGenerator.Translate(program, program.Reporter)
        .SelectMany(boogieProgram => boogieProgram.Item2.Procedures).SelectMany(procedure => procedure.Ensures)
        .Where(ensures => !ensures.Free && ensures.Condition is Bpl.LiteralExpr).ToList();
      Assert.NotEmpty(postconditions);
      Assert.All(postconditions, ensures => Assert.Equal(uri, (ensures.Condition.tok as IOrigin)?.Uri));
      Assert.NotEqual(uri, (Bpl.Expr.False.tok as IOrigin)?.Uri);
    }
    finally {
      Bpl.Expr.False.tok = token;
    }
  }
}
