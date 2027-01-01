// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// What a loop or an opaque block in an iterator lets a yield, the client at a yield, or an allocation change

class Cell {
  var data: int
  constructor () ensures data == 0 { data := 0; }
}

iterator LoopWithoutClause(c: Cell)
{
  var v := c.data;
  for i := 0 to 1 { yield; }
  assert c.data == v; // error: the client may change c
}

iterator HistoryAfterBlock() yields (x: int)
{
  opaque modifies {} ensures |xs| == 1 { yield; }
  assert false; // error: the yield in the block extends xs
}

iterator YieldCount() yields (x: int)
{
  opaque ensures |xs| == 1 { yield; }
  yield;
  assert false; // error: the verifier counts the yield in the block
}

iterator FreshSinceLastYield() yields (n: Cell?)
  yield ensures n != null ==> fresh(n)
{
  label L:
  opaque modifies this`n ensures n != null && fresh@L(n) {
    n := new Cell();
    yield;
  }
  yield; // error: n was allocated before the yield in the block
}

ghost method {:axiom} PutBack(i: AddedBackByCall, n: Cell)
  modifies i`_new
  ensures i._new == old(i._new) + {n}

iterator AddedBackByCall() yields (x: int)
{
  var n := new Cell();
  opaque modifies this ensures n in _new { _new := {}; yield; PutBack(this, n); }
  assert n.data == 0; // error: the client may change n while it is not in _new
}

iterator MayBeRemovedFromNew() yields (x: int)
{
  var n := new Cell();
  for i := 0 to 1 modifies this { yield; }
  assert n in _new; // error: the loop may have removed n from _new
}

iterator NewArrayInLoop() yields (x: int)
{
  var a: array?<int> := null;
  var i := 0;
  while i < 1 modifies {} invariant i <= 1 && (i == 1 ==> a != null && a in _new) { a := new int[3]; i := i + 1; }
  assert false; // error: the allocation adds a to _new
}

iterator Reads(c: Cell)
  reads c
{
  var d := c.data;
  for i := 0 to 1 { yield; }
  assert c.data == d;
}

iterator OwnObjects() yields (x: int)
{
  var n := new Cell();
  x := 5;
  for i := 0 to 1 modifies {} { yield; }
  assert n.data == 0 && n in _new && x == 5;
  opaque modifies {} { yield; }
  assert n.data == 0 && n in _new && x == 5;
}

iterator NoYield(c: Cell) yields (x: int)
  modifies c
{
  c.data := 0;
  opaque modifies {} { var m := new Cell(); }
  assert c.data == 0 && |xs| == 0;
}

iterator BlockInLoopTerminates()
{
  var i := 0;
  while i < 1 modifies {} {
    opaque modifies {} { yield; }
    i := i + 1;
  }
}

iterator HistoryInFrame() yields (x: int)
{
  yield;
  opaque modifies this { yield; opaque modifies this }
  assert |xs| >= 1; // error: the inner block may set xs to []
}
