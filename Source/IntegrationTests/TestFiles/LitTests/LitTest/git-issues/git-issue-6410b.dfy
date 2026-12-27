// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// These checks apply without --reads-clauses-on-methods.

class Cell { var data: nat }

function ForBoundInFunction(c: Cell): int {
  assert true by {
    for i := 0 to c.data {}  // error: insufficient reads clause
  }
  0
}

method OpaqueModifies(s: seq<Cell>, i: int)
  modifies set c | c in s
{
  opaque
    modifies {s[i]}  // error: index out of range
  {
  }
}
