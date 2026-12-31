// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"

method MainOperatorNotUsedByAnyStep(a: int) {
  calc < {
    a;
    == a;
  }
  assert a < a; // error: the only step is a == a
}

method OperatorBeforeFinalHint(a: int) {
  calc {
    a;
    == a;
    < { assert true; }
  }
  assert a < a; // error: the < before the final hint belongs to no checked step
}
