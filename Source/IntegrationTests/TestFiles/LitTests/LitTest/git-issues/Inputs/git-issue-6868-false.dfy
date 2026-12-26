// See ../git-issue-6868.dfy. Each "assert false" was provable.

class Cell {
  var data: int
  constructor () { data := 0; }
}

iterator HistoryAfterLoop() yields (x: int)
{
  var i := 0;
  while i < 1 modifies {} invariant i <= 1 && |xs| >= i { yield; i := i + 1; }
  assert false; // error
}

iterator HistoryAfterBlock() yields (x: int)
{
  opaque modifies {} ensures |xs| == 1 { yield; }
  assert false; // error
}

iterator YieldCount() yields (x: int)
{
  opaque modifies this ensures |xs| == 1 { yield; }
  yield;
  assert |xs| == 2;
  assert false; // error
}

iterator NewInLoop() yields (x: int)
{
  var n: Cell? := null;
  var i := 0;
  while i < 1 modifies {} invariant i <= 1 && (i == 1 ==> n != null && n in _new) { n := new Cell(); i := i + 1; }
  assert false; // error
}

iterator NewInBlock() yields (x: int)
{
  opaque modifies {} ensures _new != {} { var n := new Cell(); assert n in _new; }
  assert false; // error
}

iterator NewArrayInLoop() yields (x: int)
{
  var n: array?<int> := null;
  var i := 0;
  while i < 1 modifies {} invariant i <= 1 && (i == 1 ==> n != null && n in _new) { n := new int[3]; i := i + 1; }
  assert false; // error
}

method Make() returns (n: Cell)
  ensures fresh(n)
{
  n := new Cell();
}

iterator CallInLoop() yields (x: int)
{
  var n: Cell? := null;
  var i := 0;
  while i < 1 modifies {} invariant i <= 1 && (i == 1 ==> n != null && n in _new) { n := Make(); i := i + 1; }
  assert false; // error
}

iterator NewInYield() yields (x: Cell?)
{
  var i := 0;
  while i < 1 modifies this`x invariant i <= 1 && (i == 1 ==> x != null && x in _new) { yield new Cell(); i := i + 1; }
  assert false; // error
}
