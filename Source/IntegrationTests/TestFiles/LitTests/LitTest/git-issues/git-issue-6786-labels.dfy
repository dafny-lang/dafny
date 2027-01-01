// RUN: %exits-with 2 %resolve "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

abstract module A {
  class C { var f: int }

  method Block(c: C) modifies c {
    label K: label L: { c.f := 1; }
    assert old@K(c.f) == old@L(c.f);
  }

  method If(c: C) modifies c {
    label L: if c.f == 0 { c.f := 1; }
    assert old@L(c.f) == 0 ==> c.f == 1;
  }

  method IfStar(c: C) modifies c {
    label L: if * { c.f := 1; }
    assert c.f == old@L(c.f) || c.f == 1;
  }

  method While(c: C) modifies c {
    label L: while c.f < 0 { c.f := c.f + 1; }
    assert old@L(c.f) >= 0 ==> c.f == old@L(c.f);
  }

  method Assert(x: int) requires x == 1 {
    assert L: x == 1;
    assert x == 1 by { reveal L; }
  }

  method Break() {
    if true { while true { break; } }
  }
}

// The merged statements keep the inherited labels, which the inherited assertions refer to
module Kept refines A {
  method Block(c: C) { label L: { } }
  method If(c: C) { if ... { } }
  method IfStar(c: C) { label M: if true { } assert old@M(c.f) == old@L(c.f); }
  method While(c: C) { while ... { } }
  method Assert(x: int) { assert ...; }
  method Break() { if ... { label L: assert true; while ... { } } label L: assert true; }
}

// So the refining module cannot use them for another statement
module Shadowed refines A {
  method Block(c: C) { { } label K: assert true; } // error
  method If(c: C) { if ... { } label L: assert true; } // error
  method IfStar(c: C) { if true { } label L: assert true; } // error
  method While(c: C) { while ... { } label L: assert true; } // error
  method Assert(x: int) { assert ...; assert L: true; } // error
}
