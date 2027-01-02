// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// The specification of a prefix lemma must use the same types as the specification of its extreme lemma,
// including the types that are inferred. Here, each "x" has type seq<int>, not NonEmpty.

type NonEmpty = s: seq<int> | |s| > 0 witness [0]
const c: NonEmpty := [1]

greatest lemma BoundVariable()
  ensures forall x :: x != c ==> |x| > 0 // error: does not hold for []
{ }

least lemma BoundVariableInPrecondition()
  requires exists x :: x != c && |x| == 0
  ensures false // error: the precondition holds for []
{ }

greatest lemma TypeTest()
  ensures forall x {:trigger |x|} :: x != c ==> x is NonEmpty // error: does not hold for []
{ }

ghost predicate ForAll<T(!new)>(f: T -> bool) {
  forall t: T :: f(t)
}

greatest lemma TypeArgument()
  ensures ForAll(x => x != c ==> |x| > 0) // error: does not hold for []
{ }

greatest lemma Correct()
  ensures forall x :: x != c ==> |x| > 0 || x == []
{ }

method Main() {
  BoundVariable();
  var e: seq<int> := [];
  assert e != c;
  assert |e| > 0;
  print 1 / |e|;
}
