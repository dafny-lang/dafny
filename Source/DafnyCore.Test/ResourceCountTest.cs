using Microsoft.Dafny;

namespace DafnyCore.Test;

public class ResourceCountTest {
  // Under ar, "+" is no sign.
  [CulturedFact(["ar"])]
  public void ExponentSignIgnoresTheAmbientCulture() {
    Assert.True(DafnyOptions.TryParseResourceCount("1e+6", out var count));
    Assert.Equal(1000000U, count);
  }
}
