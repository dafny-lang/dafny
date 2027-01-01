// RUN: %testDafnyForEachResolver --expect-exit-code=2 "%s"

opaque function F(x: int): int { x + 1 }

class C {
  opaque function M(x: int): int { x }
}

module Lib {
  opaque function H(): int { 0 }
}

method Calls(c: C) {
  reveal_F();
  C.reveal_M();
  c.reveal_M();
  Lib.reveal_H();
  reveal_(); // names nothing to reveal, so no hint
}

// The statements that the errors suggest
method Statements(c: C) {
  reveal F, C.M, c.M, Lib.H;
}

// A program's own lemma named like the reveal lemma of an opaque function
opaque function G(): int { 1 }

lemma reveal_G() {}

method Own() {
  reveal_G();
}
