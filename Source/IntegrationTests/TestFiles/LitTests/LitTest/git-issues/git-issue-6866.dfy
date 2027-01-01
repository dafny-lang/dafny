// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"

class Cell { ghost var f: int }

ghost predicate P(b: bool) requires b ensures b { true }

ghost method Lambda(c: Cell)
  requires c.f == 0
  modifies c
{
  c.f := 1;
  var g := () requires c.f == 1 reads c => P(old(c.f) == 0);
  var h := () requires c.f == 1 reads c => P(old(c.f) == 1); // error: precondition
}

ghost method Reveal(c: Cell)
  requires c.f == 0
  modifies c
{
  c.f := 1;
  assert L: old(c.f) == 0;
  reveal L;
  assert false; // error
}

ghost method Forall(c: Cell)
  requires c.f == 0
  modifies c
{
  c.f := 1;
  forall i: Cell | i in {c} && old(i.f) == 0 {
    i.f := 5;
  }
  assert c.f == 5;
  assert c.f == 1; // error
}
