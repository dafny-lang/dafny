// RUN: %exits-with 4 %verify --allow-warnings "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// An opaque block without a body assumes its ensures clauses. It may change the mutable variables that they
// mention, which count as assigned after it, and it has the same effect on the heap as an opaque block with a body.

class Cell {
  var data: int
}

method IssueExample(s: int) returns (r: int) {
  var y := 1;
  r := s;
  opaque
    ensures s < r
  assert s < r && y == 1;
  assert r == s + 1; // error: the block may have changed r to any value above s
}

method Assigned(s: int) returns (r: int)
  ensures s < r
{
  opaque
    ensures s < r
}

method ModifiesClause(s: int, c: Cell, d: Cell) returns (r: int)
  requires c != d && c.data == 5 && d.data == 5
  modifies c, d
{
  r := s;
  opaque
    modifies d
    ensures s < r
  assert c.data == 5;
  assert d.data == 5; // error: the block may have changed d
}

method NoModifiesClause(s: int, c: Cell) returns (r: int)
  requires c.data == 5
  modifies c
{
  r := s;
  opaque
    ensures s < r
  assert c.data == 5; // error: like a block with a body, the block may have changed c
}

class Counter {
  var count: int
  const step := 1

  constructor (start: int) {
    count := start;
    opaque
      ensures assigned(count) && step == 1 // a constant field is not in the frame
    new;
    assert count == start; // error: before new;, the block may have changed count
  }

  method Increment()
    modifies this
  {
    opaque
      modifies this
      ensures count == old(count) + 1
    assert count == old(count) + 1;
  }
}
