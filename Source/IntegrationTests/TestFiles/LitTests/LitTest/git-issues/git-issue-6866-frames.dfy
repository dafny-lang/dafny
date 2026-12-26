// RUN: %exits-with 4 %verify --type-system-refresh=false --general-traits=legacy --general-newtypes=false "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// The legacy resolver allows "old" in the clauses that say what a lambda expression reads or an opaque block modifies.
// There, too, "old" denotes the old state of the method.  (The other resolver rejects these programs.)

class Cell {
  ghost var f: int
  ghost var o: Cell?
}

ghost method Reads(c: Cell, d: Cell, e: Cell)
  requires c.o == d && d != e && e != c
  modifies c
{
  c.o := e;
  var g := () requires c.o == e reads c, old(c.o) => e.f; // error: reads d, not e
}

ghost method Modifies(c: Cell, d: Cell, e: Cell)
  requires c.o == d && d != e && e != c && c != d
  modifies c, d
{
  c.o := e;
  d.f := 0;
  opaque ensures d.f == 1 modifies old(c.o) {
    d.f := 1;
  }
  assert false; // error: this block used to be assumed not to change d.f
}

ghost method ModifiesNew(c: Cell, d: Cell, e: Cell)
  requires c.o == d && d != e && e != c
  modifies c, d, e
{
  c.o := e;
  opaque modifies old(c.o) {
    e.f := 1; // error: modifies
  }
}

ghost method Control(c: Cell, d: Cell, e: Cell)
  requires c.o == d && d != e && e != c && c != d
  modifies c, d
{
  c.o := e;
  c.f, d.f := 3, 0;
  var ef := e.f;
  var g := () requires c.o == e reads c, old(c.o) => d.f;
  assert g() == 0;
  opaque ensures d.f == 1 modifies old(c.o) {
    d.f := 1;
  }
  assert c.f == 3 && e.f == ef && d.f == 1 && g() == 1;
  assert false; // error
}
