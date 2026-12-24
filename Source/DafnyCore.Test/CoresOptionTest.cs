using System.Globalization;
using Microsoft.Dafny;

namespace DafnyCore.Test;

public class CoresOptionTest {
  private const string OutOfRange = "Number of cores to use must be between 1 and 2147483647";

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
  [InlineData("50,5%", "Could not parse percentage 50,5%")]
  [InlineData("NaN%", OutOfRange)]
  [InlineData("-50%", OutOfRange)]
  [InlineData("2147483648", OutOfRange)]
  [InlineData("99999999999999999999", OutOfRange)]
  public void InvalidValueIsRejected(string value, string error) {
    Assert.Equal(error, ParseCores(value, CultureInfo.GetCultureInfo("de-DE")).Error);
  }

  // The percentage gives more cores than int.MaxValue, but fewer than uint.MaxValue, on any machine.
  [Fact]
  public void IntMaxValueIsTheLargestCount() {
    Assert.Equal(((uint)int.MaxValue, (string?)null), ParseCores("2147483647", CultureInfo.InvariantCulture));
    var percentage = (1.5 * int.MaxValue / Environment.ProcessorCount * 100).ToString(CultureInfo.InvariantCulture);
    Assert.Equal(OutOfRange, ParseCores($"{percentage}%", CultureInfo.InvariantCulture).Error);
  }
}
