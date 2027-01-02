// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"

type True = b: bool | b witness true

class Cell {
  var data: int
  var next: Cell?
  constructor () {}
  twostate function Previous(x: int := old(data)): int { x }
}

twostate function Allocated(c: Cell, y: True := old(allocated(c))): True { y }

method Label() {
  var c := new Cell();
  label L:
  ghost var r := Allocated@L(c);
  assert r == false; // error: Allocated@L(c) is true
}

twostate lemma SameData(c: Cell, x: int := old(c.data))
  requires x == old(c.data)
{}

twostate predicate Unchanged(c: Cell, y: bool := unchanged(c)) reads c { y }
twostate predicate Fresh(new c: Cell, y: bool := fresh(c)) { y }
twostate function CallsPrevious(c: Cell, y: int := c.Previous()): int { y }

twostate function Add(c: Cell, x: int, y: int := old(c.data + x)): int { y }
twostate function AddSuchThat(c: Cell, x: int, y: int := old(var z :| z == c.data + x; z)): int { y }

twostate function Above(x: int, y: int := var z :| z > x; z): int { y }
twostate function AbovePrevious(c: Cell, y: int := Above(old(c.data))): int { y }

method Labels(c: Cell)
  modifies c
{
  var d := new Cell();
  c.data := 1;
  label L:
  assert Unchanged@L(c) && !Fresh@L(d);
  c.data := 2;
  SameData@L(c);
  assert c.Previous@L() == CallsPrevious@L(c) == 1;
  assert Add@L(c, c.data) == AddSuchThat@L(c, c.data) == 3;
  assert AbovePrevious@L(c) == AbovePrevious@L(c) > 1;
  assert AbovePrevious@L(c) > old(c.data); // error: the previous state is the one at L
}

method Arguments(c: Cell, d: Cell)
  requires c.data == 0 && d.data == 5
  modifies c
{
  c.data, c.next := 1, d;
  assert Add(c, c.data) == AddSuchThat(c, c.data) == 1;
  assert c.next.Previous() == 5;
  assert Add(c, c.data) == old(c.data + c.data); // error: the argument is evaluated in the current state
}
