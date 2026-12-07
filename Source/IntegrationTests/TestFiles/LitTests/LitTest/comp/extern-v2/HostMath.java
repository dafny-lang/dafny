package host;

import java.math.BigInteger;

public final class HostMath {
  private HostMath() {}

  public static BigInteger increment(BigInteger value) {
    return value.add(BigInteger.ONE);
  }
}
