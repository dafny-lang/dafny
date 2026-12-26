// See ../git-issue-6868.dfy. What a yield does preserve is still known after a loop or an opaque block.

class Cell {
  var data: int
  constructor () ensures data == 0 { data := 0; }
  method Set() modifies this { data := 1; }
}

iterator Reads(c: Cell) yields (x: int)
  reads c
{
  ghost var d := c.data;
  var i := 0;
  while i < 2 { yield; i := i + 1; }
  assert c.data == d;
  while i < 4 modifies {} { yield; i := i + 1; }
  assert c.data == d;
  opaque modifies {} { yield; }
  assert c.data == d;
}

iterator OwnObjects() yields (x: int)
{
  var n := new Cell();
  x := 5;
  var i := 0;
  while i < 2 modifies {} {
    var m := new Cell();
    m.Set();
    yield;
    i := i + 1;
  }
  assert n.data == 0 && n in _new && x == 5;
  opaque modifies {} { yield; var m := new Cell(); }
  assert n.data == 0 && n in _new && x == 5;
  assert fresh(_new);
  while i < 4 invariant n in _new && n.data == 0 { yield; i := i + 1; }
  yield;
  assert n.data == 0;
}

iterator NoYield(c: Cell) yields (x: int)
  modifies c
{
  c.data := 0;
  var i := 0;
  while i < 2 modifies {} { var m := new Cell(); i := i + 1; }
  assert c.data == 0 && |xs| == 0;
  opaque modifies {} { var m := new Cell(); }
  assert c.data == 0 && |xs| == 0;
  yield;
  assert |xs| == 1;
}

iterator History() yields (x: int)
{
  var i := 0;
  while i < 2 modifies {} invariant i <= 2 && |xs| == i { yield; i := i + 1; }
  opaque modifies {} ensures |xs| == 3 { yield; }
  yield;
  assert |xs| == 4;
}
