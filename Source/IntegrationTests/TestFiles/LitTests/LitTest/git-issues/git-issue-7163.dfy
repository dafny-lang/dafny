// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"

class C {
  var x: int
}

twostate lemma UnsoundRevealOld(c: C)
  requires P: c.x == 1
  ensures old(c.x) == 1 // error: postcondition
{
  var _ := old(reveal P; c.x);
}

twostate lemma UnsoundRevealOldInBy(c: C)
  requires P: c.x == 1
  ensures old(c.x) == 1 // error: postcondition
{
  var _ := old(assert true by { reveal P; } c.x);
}

twostate lemma UnsoundRevealOldInCalc(c: C)
  requires P: c.x == 1
  ensures old(c.x) == 1 // error: postcondition
{
  var _ := old(calc { 1; == { reveal P; } 1; } c.x);
}

twostate lemma ValidRevealOld(c: C)
  requires P: c.x == 1
  requires Q: old(c.x) == 0
  ensures old(c.x) == 0 && c.x == 1
{
  var _ := old(reveal P; reveal Q; c.x);
}

twostate lemma ValidRevealWithOldInside(c: C)
  requires R: old(c.x) == 0 && c.x == 1
  ensures old(c.x) == 0 && c.x == 1
{
  var _ := old(reveal R; c.x);
  reveal R;
}

lemma OneStateHelper(c: C)
  requires c.x == 0
  ensures c.x == 0
{
}

twostate lemma ValidLemmaCallInOld(c: C)
  requires old(c.x) == 0
  ensures old(c.x) == 0
{
  var _ := old(OneStateHelper(c); c.x);
}

lemma OneStateReveal(c: C)
  requires P: c.x == 1
  ensures c.x == 1
{
  var _ := old(reveal P; c.x);
  reveal P;
}
