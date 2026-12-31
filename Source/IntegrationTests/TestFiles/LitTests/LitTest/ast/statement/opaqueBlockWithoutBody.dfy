// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %exits-with 2 %resolve --enforce-determinism "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"

class Cell {
  var data: int
  constructor () {
    data := 0;
  }
}

method Havoc(c: Cell)
  modifies c
{
  c.data := 1;
  opaque modifies c
  assert c.data == 1; // error
}

method KeepsTheRest(c: Cell, d: Cell, n: int)
  requires d != c && d.data == 3
  modifies c
{
  var k := n;
  opaque modifies c
  assert d.data == 3 && k == n;
}

ghost method GhostContext(c: Cell)
  modifies c
{
  var d := c.data;
  opaque modifies c
  assert c.data == d;
}

method FollowedByBlock(c: Cell)
  modifies c
{
  opaque modifies c
  {
    c.data := 2;
  }
  assert c.data == 2; // error: the block statement is the body of the opaque block
}

method OutsideTheFrame(c: Cell, d: Cell)
  modifies c
{
  opaque modifies d // error: d is not in the enclosing modifies clause
}
