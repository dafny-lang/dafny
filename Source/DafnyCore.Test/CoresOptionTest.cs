using System.Globalization;
using Microsoft.Dafny;

namespace DafnyCore.Test;

public class CoresOptionTest {
  private static (uint Cores, string? Error) ParseCores(string value, CultureInfo culture) {
    var ambient = CultureInfo.CurrentCulture;
    CultureInfo.CurrentCulture = culture;
    try {
      var result = BoogieOptionBag.Cores.ParseAlone(["--cores", value]);
      return result.Errors.Count == 0
        ? (result.GetValue(BoogieOptionBag.Cores), null)
        : (0, result.Errors[0].Message);
    }
    finally {
      CultureInfo.CurrentCulture = ambient;
    }
  }

  // Under de-DE "." groups digits, and under ar "+" is no sign.
  [Theory]
  [InlineData("50.5%", "de-DE")]
  [InlineData("+5", "ar")]
  [InlineData("+50%", "ar")]
  public void ValueIgnoresTheAmbientCulture(string value, string culture) {
    var invariant = ParseCores(value, CultureInfo.InvariantCulture);
    Assert.Null(invariant.Error);
    Assert.Equal(invariant, ParseCores(value, CultureInfo.GetCultureInfo(culture)));
  }

  // de-DE would read "50,5%" as 50.5%.
  [Theory]
  [InlineData("50,5%")]
  [InlineData("NaN%")]
  [InlineData("-50%")]
  [InlineData("2147483648")]
  public void InvalidValueIsRejected(string value) {
    Assert.NotNull(ParseCores(value, CultureInfo.GetCultureInfo("de-DE")).Error);
  }

  // More cores than int.MaxValue, but fewer than uint.MaxValue, on any machine.
  [Fact]
  public void PercentageBeyondIntMaxValueCoresIsRejected() {
    var percentage = (1.5 * int.MaxValue / Environment.ProcessorCount * 100).ToString(CultureInfo.InvariantCulture);
    Assert.NotNull(ParseCores($"{percentage}%", CultureInfo.InvariantCulture).Error);
  }
}
