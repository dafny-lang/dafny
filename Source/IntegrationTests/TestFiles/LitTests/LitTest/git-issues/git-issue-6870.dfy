// RUN: %testDafnyForEachResolver "%s"

class Cell { var f: int }

iterator Increment(c: Cell)
  modifies c
  ensures c.f == old(c.f) + 1
{
  yield;
  c.f := c.f + 1;
}
