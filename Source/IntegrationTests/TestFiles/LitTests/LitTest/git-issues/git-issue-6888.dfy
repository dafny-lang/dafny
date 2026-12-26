// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"

// The ensures clauses of an iterator are checked even if its body has no other proof obligation.

iterator Empty()
  ensures false // error
{
}

method Client() {
  var it := new Empty();
  var more := it.MoveNext();
  if !more {
    assert false; // follows from the ensures clause of Empty
  }
}

iterator YieldOnly()
  ensures false // error
{
  yield;
}

iterator Outs(n: int) yields (x: int)
  ensures |xs| == n // error
{
}

iterator Local()
  ensures false // error
{
  var x: int;
}

iterator GhostLocal()
  ensures false // error
{
  ghost var y := 3;
}

iterator Block()
  ensures false // error
{
  {
  }
}

// One of the two clauses holds.
iterator TwoClauses() yields (x: int)
  ensures xs == []
  ensures x == 5 // error
{
}

// These were rejected before.

iterator WithObligation() yields (x: int)
  ensures |xs| == 2 // error
{
  yield 1;
}

method Method()
  ensures false // error
{
}

// These clauses hold.

iterator EmptyHolds(n: nat)
  requires n < 10
  ensures n < 20
{
}

iterator YieldOnlyHolds(n: nat)
  ensures n + 1 > 0
{
  yield;
}

iterator OutsHold(n: int) yields (x: int)
  requires n == 0
  ensures |xs| == n
{
}

iterator GhostLocalHolds() yields (x: int)
  ensures xs == []
{
  ghost var y := 3;
}

method ClientHolds() {
  var it := new OutsHold(0);
  var more := it.MoveNext();
  if !more {
    assert it.xs == [];
  }
}
