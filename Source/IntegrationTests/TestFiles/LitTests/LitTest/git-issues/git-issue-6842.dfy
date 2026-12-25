// RUN: %testDafnyForEachResolver "%s"

codatatype Stream = Cons(head: int, tail: Stream)

// The only trigger term for the induction hypothesis is `s !=#[k] t`.
lemma Keep(k: nat, s: Stream, t: Stream)
  requires s !=#[k] t
  ensures s !=#[k] t
{
}

predicate P(b: bool)

// The trigger term for the precondition is `s !=#[k] t`, not `P(s !=#[k] t)`, whose translation contains a negation.
lemma Nested(s: Stream, t: Stream)
  requires forall k: nat :: P(s !=#[k] t)
  ensures P(s !=#[2] t)
{
}
