// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"

abstract module A {
  ghost function Div(x: int): int
    requires x != 0

  ghost predicate P(x: int)
}

module B refines A {
  // {:autoReq} still adds y != 0 inside the quantifier, but adds no precondition to P
  ghost predicate {:autoReq} P(x: int) {
    (exists y :: Div(y) == 0) || Div(x) == 0 // error
  }

  ghost predicate {:autoReq} Q(x: int) { Div(x) == 0 }
}
