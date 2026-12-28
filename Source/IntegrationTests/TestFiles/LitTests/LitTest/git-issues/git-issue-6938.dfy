// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"

abstract module A {
  function Div(x: int): int requires x != 0 { 10 / x }

  ghost predicate P(x: int)

  function {:autoReq} F(x: int): int { Div(x) }
}

module B refines A {
  // {:autoReq} has no effect on P, which refines A.P
  ghost predicate {:autoReq} P(x: int) {
    (exists y :: Div(y) == 0) || Div(x) == 0 // error: both calls
  }

  ghost predicate {:autoReq} Q(x: int) { Div(x) == 0 }

  method M() { print F(0), "\n"; } // error: F keeps the precondition inferred in A
}
