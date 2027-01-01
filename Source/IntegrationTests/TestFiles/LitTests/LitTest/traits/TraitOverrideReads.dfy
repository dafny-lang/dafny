// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// The override axiom equates J.F and C.F wherever C.F's precondition holds, so C.F must read no more
// than J.F there, not just where J.F's precondition holds.

trait J extends object {
  function F(): int requires false
  function G(): int requires false
}

class C extends J {
  var x: int
  function F(): int reads this { x } // error: C.F can be called where J.F cannot, and reads more
  function G(): int requires false reads this { x }
}
