// RUN: %exits-with 4 %verify --allow-deprecation --print:- "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

abstract module A {
  class C { var f: int }

  method If(c: C) modifies c {
    c.f := 0;
    label L: if c.f == 0 { c.f := 1; }
  }

  method While(c: C) modifies c {
    c.f := 0;
    label L: while c.f < 1 { c.f := c.f + 1; }
  }
}

module B refines A {
  method If(c: C) {
    ...;
    label M: label N: if ... { }
    assert old@M(c.f) == old@N(c.f) == old@L(c.f) == 0;
    assert old@M(c.f) == c.f; // error
  }

  method While(c: C) {
    ...;
    label M: while ... { }
    assert old@M(c.f) == old@L(c.f) == 0;
    assert old@M(c.f) == c.f; // error
  }
}
