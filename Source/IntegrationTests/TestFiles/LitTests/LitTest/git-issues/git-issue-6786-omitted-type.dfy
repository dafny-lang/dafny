// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"

abstract module A {
  method NonNeg() returns (r: int)
    ensures r >= 0
  {
    var x: nat :| true;
    r := x;
  }
}

module B refines A {
  method NonNeg() returns (r: int) {
    var x := -1; // error: x is still a nat
  }
}
