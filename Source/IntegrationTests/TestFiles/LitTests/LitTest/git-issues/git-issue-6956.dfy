// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"

abstract module A {
  function F(): int
  const x: int := F()
  lemma L() ensures x == F() { }
}

abstract module B refines A {
  import Q = A
  function F(): int { Q.F() + 1 }
  ghost const x: int
  lemma False() ensures false { L(); } // error: would verify if x were Q.F()
}
