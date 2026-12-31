// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

function F(x: int): nat
  requires 0 < x
{
  if 0 < x then 0 else F(x) + 1
}

function Frame(n: nat): set<object> { {} }

method Modifies(x: int)
  requires 0 < x
  modifies Frame(F(x))
{
}

method Caller() {
  Modifies(0); // error (twice): precondition violation, and so F(0) is not defined
}

method Decreases(x: int)
  requires 0 < x
  decreases F(x), x
{
  Decreases(0); // error (twice): precondition violation, and so F(0) is not defined
}

method LoopEntry() {
  var x := 0;
  while x < 0
    invariant 0 < x // error: does not hold on entry
    invariant F(x) == 0
    decreases F(x) - x
  {
    x := x + 1;
  }
}

method LoopDecreases() {
  var x := 1;
  while 0 < x
    invariant 0 < x // error: not maintained
    decreases F(x), x
  {
    x := 0;
  }
}

method Good(x: int)
  requires 0 < x
  decreases F(x), x
{
  if 1 < x {
    Good(x - 1);
  }
}
