// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"

class Node {
  var data: int
  var next: Node?
}

method ClauseChangedByBody(c: Node)
  requires c.next != null && c.next != c
  modifies c
{
  opaque // error: c.next is not in the enclosing modifies clause
    modifies c, c.next
  {
    c.next.data := 5;
    c.next := c; // now c.next is in the enclosing modifies clause, but that comes too late
  }
}

method ReturnInBody(c: Node, d: Node)
  modifies c
{
  opaque // error: d is not in the enclosing modifies clause
    modifies d
  {
    d.data := 5;
    return; // the body does not reach its end
  }
}

method AllowedBeforeTheBody(c: Node, d: Node)
  requires c.next == c
  modifies c
  ensures d != c ==> d.data == old(d.data)
{
  opaque
    modifies c, c.next
  {
    c.next := d; // d is not in the enclosing modifies clause, but the block does not modify it
  }
}
