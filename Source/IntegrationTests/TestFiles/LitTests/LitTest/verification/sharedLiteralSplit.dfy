// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// "x in {}" translates to a literal that Boogie shares among all programs, so it has no location of its own.

method Ensures(x: int)
  ensures x in {}
{
}

method AssertImplication(x: int, b: bool) {
  assert b ==> x in {};
}
