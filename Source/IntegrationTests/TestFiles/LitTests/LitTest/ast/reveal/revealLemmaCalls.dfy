// RUN: %testDafnyForEachResolver "%s" -- --allow-warnings

opaque function F(x: int): int { x + 1 }
opaque const K := 3

class C {
  opaque function M(x: int): int { x }
}

module Lib {
  opaque function G(): int { 0 }
}

method Calls(c: C) {
  reveal_F();
  reveal_K();
  C.reveal_M();
  c.reveal_M();
  Lib.reveal_G();
  var y := (reveal_F(); F(2));
}

function ByMethod(): int { 0 } by method {
  reveal_F();
  return 0;
}

iterator Iter() {
  reveal_F();
}

// The prefix lemma L# repeats the call, which is reported once.
greatest lemma L() {
  reveal_F();
}

// The prefix predicate P# repeats the call, which is reported once.
greatest predicate P() {
  reveal_F(); true
}

datatype D = A | B

// The flattened match repeats the call in its cases for A and B, which is reported once.
method Match(d: D) {
  match d
  case A | B => reveal_F();
}

// B's copy of A.M repeats the call, which is reported once.
abstract module A {
  opaque function H(): int { 0 }

  method M() {
    reveal_H();
  }
}

module B refines A {}

// Dafny does not generate this lemma, so calling it is not reported.
lemma reveal_X() {}

method Own() {
  reveal_X();
}

method Statements(c: C) {
  reveal F, K, C.M, c.M, Lib.G;
  var y := (reveal F; F(2));
  assert F(1) == 2 && K == 3 && c.M(1) == 1 && Lib.G() == 0;
}
