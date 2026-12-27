// RUN: %testDafnyForEachResolver "%s"

datatype D = A | B

class C { var f: int }

twostate function F(c: C): int reads c { old(c.f) }

twostate lemma G(c: C) requires old(c.f) == 1 {}

method M(d: D, c: C)
  modifies c
{
  c.f := 0;
  label Before:
  match d
  case A =>
    var n := new C;
    c.f := 1;
    label Inside:
    c.f := 2;
    var m := new C;
    assert old@Before(c.f) == 0 && old@Inside(c.f) == 1;
    assert unchanged@Inside(n) && fresh@Inside(m);
    assert F@Inside(c) == 1;
    G@Inside(c);
  case B =>
}
