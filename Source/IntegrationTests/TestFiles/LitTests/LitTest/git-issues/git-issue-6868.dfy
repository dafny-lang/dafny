// NONUNIFORM: The compiled code is not what is tested; one run shows that the rejected assertions do not hold
// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %exits-with 4 %verify --type-system-refresh=false --general-newtypes=false --general-traits=legacy "%s" >> "%t"
// RUN: %verify "%S/Inputs/git-issue-6868-positive.dfy" >> "%t"
// RUN: %verify --type-system-refresh=false --general-newtypes=false --general-traits=legacy "%S/Inputs/git-issue-6868-positive.dfy" >> "%t"
// RUN: %exits-with 4 %verify "%S/Inputs/git-issue-6868-false.dfy" >> "%t"
// RUN: %exits-with 4 %verify "%S/Inputs/git-issue-6868-run.dfy" >> "%t"
// RUN: %run --no-verify --target py "%S/Inputs/git-issue-6868-run.dfy" >> "%t"
// RUN: %diff "%s.expect" "%t"

// At a yield, the caller may change any object that is not in the iterator's reads clause, and the iterator itself
// updates its _new field and its yield-history fields. What is assumed after a loop or an opaque block allows for that.

class Cell {
  var data: int
  constructor () ensures data == 0 { data := 0; }
}

method Make() returns (n: Cell)
  ensures fresh(n)
{
  n := new Cell();
}

iterator LoopWithClause(c: Cell) yields (x: int)
  modifies c
{
  c.data := 0;
  var i := 0;
  while i < 1 modifies {} { yield; i := i + 1; }
  assert c.data == 0; // error
}

iterator LoopWithoutClause(c: Cell) yields (x: int)
  requires c.data == 0
  yield requires |xs| == 0 ==> c.data == 0
{
  assert c.data == 0;
  var i := 0;
  while i < 1 { yield; i := i + 1; }
  assert c.data == 0; // error: c is outside the iterator's modifies clause, but the caller may change it
}

iterator OtherLoops(c: Cell) yields (x: int)
  modifies c
{
  c.data := 0;
  for i := 0 to 1 modifies this`x { yield 3; }
  if * {
    assert c.data == 0; // error
  }
  c.data := 0;
  var j := 0;
  while modifies {} { case j < 1 => { yield; } j := j + 1; }
  assert c.data == 0; // error
}

iterator NestedLoops(c: Cell) yields (x: int)
  modifies c
{
  c.data := 0;
  var i := 0;
  while i < 1 modifies {} {
    var j := 0;
    while j < 1 { yield; j := j + 1; }
    i := i + 1;
  }
  assert c.data == 0; // error
}

iterator OpaqueBlock(c: Cell) yields (x: int)
  modifies c
{
  c.data := 0;
  opaque modifies {} { yield; }
  assert c.data == 0; // error
}

iterator LoopInOpaqueBlock(c: Cell) yields (x: int)
  modifies c
{
  c.data := 0;
  opaque modifies {} {
    var j := 0;
    while j < 1 { yield; j := j + 1; }
  }
  assert c.data == 0; // error
}

iterator OldState(c: Cell) yields (x: int)
  reads c
  modifies c
  requires c.data == 0
  yield ensures c.data >= old(c.data)
{
  opaque modifies c ensures c.data == 5 {
    c.data := 9;
    yield;
    c.data := 5;
  }
  yield; // error: old(c.data) is the value when the caller last resumed the iterator, in the block
}

iterator RemovedFromNew() yields (x: int)
{
  var n := new Cell();
  assert n in _new;
  opaque modifies this { _new := {}; yield; }
  assert n.data == 0; // error: the caller may change what is no longer in _new
}

iterator MayBeRemovedFromNew() yields (x: int)
{
  var n := new Cell();
  opaque modifies this { }
  assert n in _new; // error: the block may have shrunk _new
}

iterator NewIsNotUnchanged() yields (x: int)
{
  opaque modifies {} { var n := new Cell(); }
  assert _new == {}; // error
}

ghost method PutBack(i: AddedBackByCall, n: Cell)
  modifies i`_new
  ensures i._new == old(i._new) + {n}

iterator AddedBackByCall() yields (x: int)
{
  var n := new Cell();
  opaque modifies this ensures n in _new { _new := {}; yield; PutBack(this, n); }
  assert n.data == 0; // error: the caller may change n while it is not in _new
}

iterator AddedBackByModify() yields (x: int)
{
  var n := new Cell();
  var i := 0;
  while i < 1 modifies this invariant n in _new {
    _new := {};
    yield;
    modify this;
    assume {:axiom} n in _new && fresh(_new);
    i := i + 1;
  }
  assert n.data == 0; // error: the caller may change n while it is not in _new
}
