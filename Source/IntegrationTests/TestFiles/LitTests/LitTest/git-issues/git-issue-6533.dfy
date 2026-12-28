// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

function Index(n: nat): nat { 2 * n }
predicate Valid(i: nat) { i < 10 }

method Main() {
  var a := new int[10];
  var s := {-1, 1};
  forall n: nat | Valid(Index(n)) && n in s { a[Index(n)] := 1; }
  assert false; // error: (but this was once provable, due to a bug)
}
