// RUN: %audit "%s" > "%t"
// RUN: %exits-with 3 %build --no-verify "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"

// An opaque block with an ensures clause and no body is an assumption: the auditor reports it,
// and the program cannot be compiled, even if the block is in a lemma.

class Cell {
  var data: int
}

method Max(a: int, b: int) returns (m: int)
  ensures m >= a && m >= b
{
  opaque
    ensures m >= a && m >= b
}

lemma Above(x: int) returns (y: int)
  ensures y > x
{
  opaque
    ensures y > x
}

method NothingAssumed(c: Cell)
  modifies c
{
  opaque modifies c
}
