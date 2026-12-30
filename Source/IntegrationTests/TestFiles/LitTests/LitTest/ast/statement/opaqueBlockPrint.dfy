// RUN: %exits-with 4 %verify --print "%t.dfy" "%s" > "%t"
// RUN: %exits-with 4 %verify "%t.dfy" >> "%t"
// RUN: %diff "%s.expect" "%t"

class C { var x: int  var y: int }

method NoClauses() {
  var t := 0;
  opaque {
    t := 5;
  }
  assert t == 5; // error: the block may have changed t
}

method M(c: C)
  modifies c
{
  c.y := 1;
  var t := 0;
  opaque
    modifies c`x
    ensures c.x == 2
  {
    c.x, t := 2, 5;
  }
  assert c.x == 2 && c.y == 1;
  assert t == 5; // error: the block may have changed t
}

datatype T = A | B

method N(t0: T, t1: T, c: C)
  modifies c
{
  c.y := 1;
  match t0 {
    case A =>
      opaque modifies (match t1 case A => {c} case B => {})
    case B =>
  }
  assert c.y == 1; // error: the block may have changed c.y
}

method O(t0: T, t1: T) returns (r: int) {
  r := 0;
  match t0 {
    case A =>
      opaque ensures (match t1 case A => r == 1 case B => r == 2)
    case B =>
  }
  assert r == 0; // error: the block may have changed r
}
