// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"

// Lambda expressions are checked in an arbitrary heap, and the updates of a forall statement are stated about a copy of
// the heap.  When a labeled assertion is revealed, it is stated about the heap saved at the label.  In all three, "old"
// denoted that heap and not the old state of the method, which proved "false".

ghost predicate P(b: bool)
  requires b
  ensures b
{ true }

class Cell {
  ghost var f: int
  ghost var o: Cell?
}

twostate predicate WasZero(c: Cell)
  requires old(c.f) == 0
{ true }

twostate predicate Unchanged(c: Cell)
  reads c
{ old(c.f) == c.f }

twostate lemma ChangedFromZero(c: Cell)
  requires old(c.f) == 0
  ensures old(c.f) == 0
{ }

// ----- lambda expressions: the old state -----

ghost method Body(c: Cell)
  requires c.f == 0
  modifies c
{
  c.f := 1;
  var g := () requires c.f == 1 reads c => P(old(c.f) == 1); // error: precondition
  var _ := g();
  assert false;
}

ghost method Requires(c: Cell)
  requires c.f == 0
  modifies c
{
  c.f := 1;
  var g := () requires c.f == 1 && P(old(c.f) == 1) reads c => 0; // error: precondition
}

ghost method Fresh()
{
  var c := new Cell;
  var g := () => P(!fresh(c)); // error: precondition
}

ghost method UnchangedExpression(c: Cell)
  requires c.f == 0
  modifies c
{
  c.f := 1;
  var g := () requires c.f == 1 reads c => P(unchanged(c)); // error: precondition
}

ghost method TwoStateFunction(c: Cell)
  requires c.f == 0
  modifies c
{
  c.f := 1;
  var g := () requires c.f == 1 reads c => P(Unchanged(c)); // error: precondition
}

ghost method TwoStatePrecondition(c: Cell)
  requires c.f == 1
  modifies c
{
  c.f := 0;
  var g := () requires c.f == 0 reads c => WasZero(c); // error: precondition
}

twostate lemma InTwoStateLemma(c: Cell)
  requires old(c.f) == 0 && c.f == 1
{
  var g := () requires c.f == 1 reads c => P(old(c.f) == 1); // error: precondition
}

// ----- reveal -----

ghost method Reveal(c: Cell)
  requires c.f == 0
  modifies c
{
  c.f := 1;
  assert L: old(c.f) == 0 && c.f == 1;
  c.f := 2;
  reveal L;
  assert false; // error
}

ghost method RevealTwoState(c: Cell)
  requires c.f == 0
  modifies c
{
  c.f := 1;
  assert L: WasZero(c) && !Unchanged(c) && !unchanged(c);
  c.f := 2;
  reveal L;
  assert false; // error
}

// ----- lambda expressions: labels, which were correct -----

ghost method Labels(c: Cell)
  requires c.f == 0
  modifies c
{
  label L:
  c.f := 1;
  var d := new Cell;
  if * {
    var g := () requires c.f == 1 reads c => P(old@L(c.f) == 1); // error: precondition
  } else if * {
    var g := () => P(!fresh@L(d)); // error: precondition
  } else if * {
    var g := () requires c.f == 1 reads c => P(unchanged@L(c)); // error: precondition
  } else {
    var g := () requires c.f == 1 reads c => P(Unchanged@L(c)); // error: precondition
  }
}

// ----- forall statements -----

ghost method ForallRange(c: Cell)
  requires c.f == 0
  modifies c
{
  c.f := 1;
  forall i: Cell | i in {c} && old(i.f) == 0 {
    i.f := 5;
  }
  assert c.f == 1; // error
}

ghost method ForallRightHandSide(c: Cell)
  requires c.f == 0
  modifies c
{
  c.f := 1;
  forall i: Cell | i in {c} {
    i.f := old(i.f);
  }
  assert c.f == 1; // error
}

ghost method ForallLeftHandSide(c: Cell, d: Cell)
  requires c != d && c.o == d
  modifies c, d
{
  c.o := c;
  c.f, d.f := 0, 0;
  forall i: Cell | i in {c} {
    (old(i.o) as Cell).f := 1;
  }
  assert d.f == 0; // error
}

// ----- controls: the facts about the old state are available, and nothing contradictory is assumed -----

ghost method LambdaControl(c: Cell)
  requires c.f == 0
  modifies c
{
  label L:
  c.f := 1;
  var d := new Cell;
  var g := () requires c.f == 1 reads c =>
    P(old(c.f) == 0) && P(old@L(c.f) == 0) && P(fresh(d)) && P(!old(allocated(d))) &&
    WasZero(c) && (ChangedFromZero(c); true);
  assert g();
  var h: () ~> nat := () requires c.f == 1 reads c => old(c.f);
  assert h() == 0;
  assert false; // error
}

ghost method LambdaBothStates(c: Cell)
  requires c.f == 0
  modifies c
{
  c.f := 1;
  var g := () requires c.f == 1 reads c => P(old(c.f) == 0 && c.f == 1) && P(!unchanged(c)) && P(!Unchanged(c));
  assert g();
}

ghost method ForallControl(c: Cell, d: Cell)
  requires c.f == 0 && d.f == 7 && c != d && c.o == d
  modifies c, d
{
  c.f, d.f, c.o := 1, 8, null;
  forall i: Cell | i in {c, d} && old(i.f) == 0 {
    i.f := old(i.f) + i.f + 10;
  }
  assert c.f == 11 && d.f == 8;
  forall i: Cell | i in {c} {
    (old(i.o) as Cell).f := 9;
  }
  assert c.f == 11 && d.f == 9;
  assert false; // error
}
