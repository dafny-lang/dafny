// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

class C {
  var b: bool
  var x: int
}

function F(c: C): int
  requires c.b
  reads if c.b then {c} else {}
{
  c.x
}

method Unsound(c: C) returns (v1: int, v2: int)
  requires !c.b
  modifies c
  ensures v1 == v2 // error
{
  c.b := true;
  c.x := 1;
  v1 := F(c);
  c.x := 2;
  v2 := F(c);
}

twostate function T(c: C): int
  requires c.b
  reads if c.b then {c} else {}
{
  c.x
}

method UnsoundTwoState(c: C) returns (ghost v1: int, ghost v2: int)
  requires !c.b
  modifies c
  ensures v1 == v2 // error
{
  c.b := true;
  c.x := 1;
  v1 := T(c);
  c.x := 2;
  v2 := T(c);
}

method UnsoundHandle(c: C, g: C ~> int) returns (v1: int, v2: int)
  requires c.b && g == F
  modifies c
  ensures v1 == v2 // error
{
  c.b := false;
  c.b := true;
  c.x := 1;
  v1 := g(c);
  c.x := 2;
  v2 := g(c);
}
