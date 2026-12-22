using Microsoft.Dafny;

namespace DafnyCore.Test;

public class ResourceCountTest {
  // Under ar, PositiveSign is "\u061C+", so a bare "+" in the exponent fails unless the invariant culture is used.
  [CulturedFact(["ar"])]
  public void ExponentSignIgnoresTheAmbientCulture() {
    Assert.True(DafnyOptions.TryParseResourceCount("1e+6", out var count));
    Assert.Equal(1000000U, count);
  }
}
