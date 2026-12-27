// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"

abstract module A {
  function F(): int
  const x: int := F()
  lemma L() ensures x == F() { }
}

abstract module B refines A {
  import Q = A
  function F(): int { 0 }
  ghost const x: int
}

abstract module C refines A {
  import Q = A
  function F(): int { 1 }
  ghost const x: int
}

abstract module D {
  import B
  import C
  lemma False() ensures false { B.L(); C.L(); } // error: this verified, since B.x and C.x were both A.F()
}

// Without an import of A, this crashed the verifier
module E refines A {
  function F(): int { 2 }
  ghost const x: int
}
