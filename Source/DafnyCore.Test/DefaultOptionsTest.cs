using Microsoft.Dafny;

namespace DafnyCore.Test;

public class DefaultOptionsTest {
  [Fact]
  public void ChangesToTheDefaultOptionsReachNoOtherReader() {
    var options = DafnyOptions.Default;
    options.Set(CommonOptionBag.WarnShadowing, true);
    Assert.False(DafnyOptions.Default.Get(CommonOptionBag.WarnShadowing));
  }
}
