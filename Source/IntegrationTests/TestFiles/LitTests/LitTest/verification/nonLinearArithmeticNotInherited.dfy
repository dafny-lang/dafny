// RUN: %verify --cores 1 "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// With one core, the solver process that verifies Trivial without nonlinear arithmetic then verifies
// ProductOfPositives, which needs it.

@DisableNonlinearArithmetic
module A {
  lemma Trivial(x: int)
    ensures x + 0 == x
  {}
}

module B {
  lemma ProductOfPositives(x: int, y: int)
    requires 0 < x && 0 < y
    ensures 0 < x * y
  {}
}
