// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

class C {}

predicate P(n: nat, c: C) {
  n == 0
}

method M() {
  var c := new C;
  assert P(0, c);
  // The induction hypothesis must not apply to c, which is not allocated in the old state
  assert old(forall n: nat, c: C {:induction n, c} :: P(n, c) && allocated(c)); // error
}
