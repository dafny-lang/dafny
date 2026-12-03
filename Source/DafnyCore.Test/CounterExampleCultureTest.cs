using System.Globalization;
using Microsoft.Boogie;
using Microsoft.Dafny;

namespace DafnyCore.Test;

public class CounterExampleCultureTest {

  // Z3 prints reals with a period, which fr-FR does not accept in a number
  // (https://github.com/dafny-lang/dafny/issues/6475).
  [Fact]
  public void ExtractModelParsesRealsRegardlessOfCulture() {
    var culture = CultureInfo.CurrentCulture;
    CultureInfo.CurrentCulture = CultureInfo.GetCultureInfo("fr-FR");
    try {
      var model = DafnyModel.ExtractModel(DafnyOptions.Default, "*** MODEL\nx -> 0.0\n*** END_MODEL\n");
      Assert.IsType<Model.Real>(model.Model.GetFunc("x").GetConstant());
    }
    finally {
      CultureInfo.CurrentCulture = culture;
    }
  }
}
