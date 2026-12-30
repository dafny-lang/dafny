// RUN: %verify --allow-deprecation --print "%t.dfy" "%s" > "%t"
// RUN: %verify --allow-deprecation "%t.dfy" >> "%t"
// RUN: %diff "%s.expect" "%t"

abstract module A {
  class C { var f: int }

  method M(c: C) modifies c {
    c.f := 0;
    if c.f == 0 { c.f := 1; }
    label L: if c.f == 1 { c.f := 2; }
    while c.f < 3 { c.f := c.f + 1; }
  }
}

module B refines A {
  method M(c: C) {
    ...;
    label L: label M: if ... { } // refines the second "if", which has the label L
    label N: while ... { }
    assert old@L(c.f) == old@M(c.f) == 1;
    assert old@N(c.f) == 2;
  }
}
