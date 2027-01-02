// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

class Cell {
  var next: Cell?
  constructor() { next := null; }
}

function Id(c: Cell): Cell reads {} { c }

method OneState() {
  var c := new Cell();
  var r := Id(c);
  assert allocated(r);
  assert old(allocated(c)); // error
}

opaque twostate function OldNext(c: Cell): Cell? { old(c.next) }

method TwoState(c: Cell)
  modifies c
{
  var d := new Cell();
  c.next := d;
  label L:
  assert allocated(OldNext@L(c));
  var e := new Cell();
  reveal OldNext();
  assert OldNext@L(c) == d;
  assert old(allocated(d)); // error
}
