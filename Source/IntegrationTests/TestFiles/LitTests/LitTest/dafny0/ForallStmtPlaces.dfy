// RUN: %verify "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

opaque function F(i: int, j: int): int { i + j }

lemma L(i: int)
  ensures forall j :: F(i, j) < F(i, j + 1)
{
  reveal F();
}

iterator Proof(n: nat)
{
  forall i | 0 <= i < n
    ensures F(i, 0) < F(i, 1)
  {
    L(i);
  }
  assert forall i :: 0 <= i < n ==> F(i, 0) < F(i, 1);
}

// The assertion needs the trigger of the quantifier in the lemma's postcondition
iterator Call(n: nat)
{
  forall i | 0 <= i < n {
    L(i);
  }
  assert 0 < n ==> F(0, 1) < F(0, 2);
}

ghost const C: int := assert F(0, 0) < F(0, 1) by { forall i | i == 0 ensures F(i, 0) < F(i, 1) { L(i); } } 0

type S = x: int | assert F(0, 0) < F(0, 1) by { forall i | i == 0 ensures F(i, 0) < F(i, 1) { L(i); } } true witness 0

newtype N = x: int | assert F(0, 0) < F(0, 1) by { forall i | i == 0 ensures F(i, 0) < F(i, 1) { L(i); } } true witness 0

method M(x: int := assert F(0, 0) < F(0, 1) by { forall i | i == 0 ensures F(i, 0) < F(i, 1) { L(i); } } 0) {}
