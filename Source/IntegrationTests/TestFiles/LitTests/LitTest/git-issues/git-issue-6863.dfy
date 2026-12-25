// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"

class Node {
  var data: int
  var next: Node?
}

method ClauseChangedByBody(c: Node)
  requires c.next != null && c.next != c
  modifies c
  ensures old(c.next).data == 5
{
  opaque // error: c.next is not in the enclosing modifies clause
    modifies c, c.next
    ensures old(c.next).data == 5
  {
    c.next.data := 5;
    c.next := c; // now c.next is in the enclosing modifies clause, but that comes too late
  }
}

method Caller(c: Node, d: Node)
  requires c != d && c.next == d && d.data == 0
  modifies c
  ensures false
{
  ClauseChangedByBody(c);
}

method ClauseNotChanged(c: Node)
  requires c.next != null && c.next != c
  modifies c
{
  opaque // error: c.next is not in the enclosing modifies clause
    modifies c, c.next
  {
    c.next.data := 5;
  }
}

method Allowed(c: Node)
  requires c.next != null && c.next != c
  modifies c, c.next
  ensures old(c.next).data == 5
{
  opaque
    modifies c, c.next
    ensures old(c.next).data == 5
  {
    c.next.data := 5;
    c.next := c;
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
