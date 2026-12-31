// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// The loop through G(i), G(i + 1) and G(i + 2) would run out of resources if a translation of the quantifier, as its
// CanCall assumption, had i + 1 or i + 2 where the definitions of their variables do not guard it, so each assertion
// below fails within them

function G(x: int): int { x }
function H(x: int): int { G(x) + 1 }

method CanCall() {
  assume {:axiom} forall i :: H(G(i)) <= H(G(i + 1)) + H(G(i + 2));
  assert G(1) == 0;
}

lemma {:axiom} L(x: int)
  ensures H(G(x)) <= H(G(x + 1)) + H(G(x + 2))

method ForallStatement() {
  forall x | 0 <= x {
    L(x);
  }
  assert G(1) == 0;
}

lemma Induction()
  ensures forall n: nat {:induction n} :: H(G(n)) == H(G(n + 1)) + H(G(n + 2))
{
}
