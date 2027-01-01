// RUN: %testDafnyForEachResolver --expect-exit-code=2 "%s"

class Cell {
  var f: int
  ghost var g: int
  constructor () { }
  constructor Update(c: Cell) modifies c { c.f := 1; }
  ghost constructor BeforeNew() { f := One(); }
  ghost constructor AfterNew() { new; f := One(); } // error
}

lemma One() returns (r: int) ensures r == 1 { r := 1; }
lemma Two() returns (r: int, s: int) { r, s := 1, 2; }
lemma Equal(x: int, y: int) requires x == y ensures x == y { }

// The call is erased, so its results can't go to compiled state

method Variable(ghost b: bool) returns (x: int)
  ensures b ==> x == 1
{
  x := 0;
  if b { x := One(); } // error
}

method OtherTargets(ghost b: bool, c: Cell, a: array<int>) returns (x: int)
  requires a.Length > 0
  modifies c, a
{
  x := 0;
  if b {
    c.f := One(); // error
    a[0] := One(); // error
    var y;
    y, x := Two(); // error
    y, c.g := Two();
  }
}

ghost method GhostMethod(c: Cell) returns (d: Cell, x: int)
  modifies c
{
  x := One();
  c.g := One();
  c.f := One(); // error
  c.f :| assume {:axiom} c.f == 1; // error
  d := new Cell.Update(c); // error: the constructor is not ghost
  d := new Cell.BeforeNew();
}

// The effects of a proof are dropped after its goal is checked, so a proof can't update the heap

method Proofs(c: Cell, a: array<int>)
  requires c.g == 0 && a.Length > 0
  modifies c, a
  ensures false
{
  assert c.g == 1 by { c.g := One(); } // error
  assert c.f == 1 by { c.f := One(); } // error
  assert a[0] == 1 by { a[0] := One(); } // error
  assert c.g == 1 by { c.g :| assume {:axiom} c.g == 1; } // error
  Equal(c.g, 1) by { c.g := One(); } // error
  forall i: int ensures c.g == 1 { c.g := One(); } // error
  calc { c.g; { c.g := One(); } 1; } // error
  assert true by {
    var x := One();
    x := One();
  }
}

function InFunction(c: Cell): int {
  assert true by { c.g := One(); } // error
  0
}
