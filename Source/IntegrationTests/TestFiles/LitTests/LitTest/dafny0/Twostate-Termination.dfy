// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

class C {
  var f: int
}

twostate lemma Bad(c: C)
  requires 0 <= c.f < old(c.f)
  decreases c.f
  ensures false
{
  Bad(c); // error: c.f does not decrease
}

twostate function BadF(c: C): int
  requires 0 <= c.f < old(c.f)
  reads c
  decreases c.f, 0
  ensures false
{
  BadL(c); // error: c.f does not decrease
  0
}

twostate lemma BadL(c: C)
  requires 0 <= c.f < old(c.f)
  decreases c.f, 1
  ensures false
{
  var x := BadF(c);
}

twostate lemma Good(c: C, n: int)
  requires n <= c.f
  decreases c.f - n
{
  if n < c.f {
    Good(c, n + 1);
  }
}
