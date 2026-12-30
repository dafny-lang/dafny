// RUN: %testDafnyForEachResolver --expect-exit-code=2 "%s"

opaque function F(x: int): int { x + 1 }
function H(x: int): int { x }
opaque function G<T>(x: T): T { x }

class C {
  opaque function M(x: int): int { x }
  opaque function N<T>(x: T): T { x }
}

method Arguments() {
  reveal F(5);
  hide H(2);
}

method TypeArguments() {
  reveal G<int>;
  reveal G<int>();
  reveal C.N<int>;
  hide G<bool>;
}

method Accepted(c: C) {
  reveal F, F(), C.M, c.M();
  hide H, H();
  reveal G, G();
}
