// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

class C {}

ghost predicate P(x: C) { true }

lemma IsAllocated(x: C)
  ensures P(x) && allocated(x)
{
}

method Method() {
  forall x: C { IsAllocated(x); }
  var c := new C;
  assert P(c);
  assert false; // error: the forall statement says nothing about c
}

iterator Iterator() {
  forall x: C { IsAllocated(x); }
  var c := new C;
  assert P(c);
  assert false; // error: the forall statement says nothing about c
}
