// See ../git-issue-6868.dfy. This verified, though it prints 7 and 8.

class Cell {
  var data: int
  constructor () { data := 0; }
}

iterator It(c: Cell) yields (x: int)
  modifies c
  yield ensures x == 0
{
  c.data := 0;
  var i := 0;
  x := 0;
  while i < 1 modifies {} { yield; i := i + 1; }
  x := c.data;
  yield; // error
}

iterator NoClause(c: Cell) yields (x: int)
  yield ensures |xs| == 2 ==> xs[1] == xs[0]
{
  var before := c.data;
  x := before;
  var i := 0;
  while i < 1 invariant i == 0 ==> xs == [] invariant i <= 1 invariant i == 1 ==> xs == [before] invariant x == before {
    yield;
    i := i + 1;
  }
  x := c.data;
  yield; // error
}

method Main() {
  var c := new Cell();
  var it := new It(c);
  var m := it.MoveNext();
  if m {
    c.data := 7;
    m := it.MoveNext();
    if m {
      assert it.x == 0;
      print it.x, "\n";
    }
  }
  var nc := new NoClause(c);
  m := nc.MoveNext();
  if m {
    c.data := 8;
    m := nc.MoveNext();
    if m {
      print nc.x, "\n";
    }
  }
}
