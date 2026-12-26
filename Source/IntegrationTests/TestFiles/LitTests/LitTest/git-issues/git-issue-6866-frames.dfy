// RUN: %exits-with 4 %verify --type-system-refresh=false --general-traits=legacy --general-newtypes=false "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// Only the legacy resolver allows "old" in the modifies clause of an opaque block.

class Cell {
  ghost var f: int
  ghost var o: Cell?
}

ghost method Modifies(c: Cell, d: Cell, e: Cell)
  requires c.o == d && d != e
  modifies c, d
{
  c.o := e;
  d.f := 0;
  opaque ensures d.f == 1 modifies old(c.o) {
    d.f := 1;
  }
  assert false; // error
}
