// RUN: %exits-with 4 %verify --cores 1 "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// With one core, one solver process verifies A's ProductOfPositives, which fails without nonlinear arithmetic,
// and then B's, which verifies with it.

@DisableNonlinearArithmetic
module A {
  lemma ProductOfPositives(x: int, y: int)
    requires 0 < x && 0 < y
    ensures 0 < x * y
  {}
}

module B {
  lemma ProductOfPositives(x: int, y: int)
    requires 0 < x && 0 < y
    ensures 0 < x * y
  {}
}
