// RUN: %testDafnyForEachResolver --expect-exit-code=2 "%s"

class C<T> {
  opaque function F(): int { 0 }
  static opaque const K: int := 0
}

method Underspecified() {
  reveal C.F, C.K;
}

method Ordinal() {
  reveal C<ORDINAL>.F;
}
