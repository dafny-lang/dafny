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
