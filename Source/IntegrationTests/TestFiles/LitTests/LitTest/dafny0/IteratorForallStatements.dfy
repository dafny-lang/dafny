// RUN: %verify "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// forall statements in the body of an iterator

opaque predicate P(i: int) { true }

lemma L(i: int)
  ensures P(i)
{
  reveal P();
}

iterator Proof(n: nat)
{
  forall i | 0 <= i < n
    ensures P(i)
  {
    L(i);
  }
  assert forall i :: 0 <= i < n ==> P(i);
}

iterator AssignElements(a: array<int>)
  modifies a
{
  forall i | 0 <= i < a.Length {
    a[i] := 0;
  }
  assert forall i :: 0 <= i < a.Length ==> a[i] == 0;
}

class C {
  var f: int
}

iterator AssignFields(s: set<C>)
  modifies s
{
  forall c | c in s {
    c.f := 1;
  }
  assert forall c :: c in s ==> c.f == 1;
}
