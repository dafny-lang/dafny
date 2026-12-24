// RUN: %testDafnyForEachResolver "%s"

codatatype Stream = Cons(head: int, tail: Stream)

lemma Keep(k: nat, s: Stream, t: Stream)
  requires s !=#[k] t
  ensures s !=#[k] t
{
}
