// RUN: %exits-with 2 %resolve "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// There are infinitely many allocated sequences, so "allocated(s)" does not bound "s" finitely.
// Allowing this call would make G(-1) hold, since every prefix predicate G#[k](-1) holds.
greatest predicate G[nat](x: int) reads ** {
  if x < 0 then (exists s: seq<object?> | allocated(s) :: G(|s|))  // error: unbounded existential
  else if x == 0 then false
  else G(x - 1)
}
