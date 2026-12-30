// RUN: %testDafnyForEachResolver "%s"

// Naming N through C<int> still reveals N in all instantiations of C.
class C<T> {
  static opaque function N(x: int): int { x + 1 }
}

method M() {
  reveal C<int>.N;
  assert C<bool>.N(1) == 2;
}
