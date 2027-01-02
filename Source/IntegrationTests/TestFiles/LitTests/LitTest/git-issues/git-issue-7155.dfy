// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"

class Cell {
  constructor() {}

  function Self(): Cell
    reads {}
  {
    this
  }
}

function F(c: Cell): Cell
  reads {}
{
  c
}

function G(c: Cell): seq<Cell>
  reads {}
{
  [c]
}

method UnsoundStatic()
  ensures false
{
  var c := new Cell();
  var r := F(c);
  assert old(allocated(c)); // error: assertion
}

method UnsoundCollection()
  ensures false
{
  var c := new Cell();
  var s := G(c);
  assert old(allocated(c)); // error: assertion
}

method UnsoundInstance()
  ensures false
{
  var c := new Cell();
  var r := c.Self();
  assert old(allocated(c)); // error: assertion
}

method ValidOldAllocated(c: Cell)
{
  var r := F(c);
  assert old(allocated(c));
  var s := G(c);
  assert old(allocated(c));
  var r2 := c.Self();
  assert old(allocated(c));
}
