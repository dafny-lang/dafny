// RUN: %exits-with 4 %verify --allow-warnings "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// An opaque block without a body assumes its ensures clauses. It may change the mutable variables that they
// mention, and it has the same effect on the heap as an opaque block with a body.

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

// As after a block with a body, a variable is definitely assigned where the ensures clause reads it.
method Guarded(b: bool) returns (r: int) {
  var x: int;
  opaque
    ensures b ==> x == 8
  if b {
    r := x;
  }
  r := x; // error: the block promises x only when b holds
}

// dafny#6363: the block tells nothing about whether c was definitely assigned before it.
method AssignedBefore() {
  var c: int;
  ghost var wasAssigned := assigned(c);
  opaque
    ensures c == 1
  assert wasAssigned; // error
}

type Big = x: int | 5 < x witness *

class Box {
  ghost var f: Big

  // dafny#7027: the same for a field before new;.
  constructor () {
    if !assigned(f) {
      opaque
        ensures assigned(f)
      assert false; // error
    }
  }

  // The same where the block is in an opaque block with a body.
  constructor Nested() {
    if !assigned(f) {
      opaque
        ensures assigned(f)
      {
        opaque
          ensures assigned(f)
      }
      assert false; // error
    }
  }
}

// An opaque block may change what an opaque block without a body in it may change.
method NestedValue() {
  var c := 0;
  opaque
    ensures c == 1
  {
    opaque
      ensures c == 1
  }
  assert false; // error
}

method NestedAssignedBefore() {
  var c: int;
  ghost var wasAssigned := assigned(c);
  opaque
    ensures c == 1
  {
    opaque
      ensures c == 1
  }
  assert wasAssigned; // error
}

// A variable that is definitely assigned before a loop stays so, also if an opaque block without a body in the loop
// may change it.
method InLoop(b: bool) returns (r: int) {
  var x: int;
  if b {
    x := 1;
  }
  if !b {
    x := 2;
  }
  for i := 0 to 3 {
    opaque
      ensures x > 0
  }
  r := x;
}

type Empty = x: int | false witness *

predicate Small(e: Empty) {
  e < 10
}

// As after a block with a body, an ensures clause that quantifies over an empty type tells the code after the block
// nothing.
method QuantifierOverEmptyType() {
  opaque
    ensures forall e: Empty :: Small(e)
  assert false; // error
}
