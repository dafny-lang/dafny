// RUN: %exits-with 2 %verify "%s" > "%t"
// RUN: %exits-with 2 %verify --type-system-refresh=false --general-newtypes=false --general-traits=legacy "%s" >> "%t"
// RUN: %exits-with 4 %verify --allow-deprecation "%S/Inputs/git-issue-6786-labels-vacuity.dfy" >> "%t"
// RUN: %run --allow-deprecation "%S/Inputs/git-issue-6786-labels-run.dfy" >> "%t"
// RUN: %diff "%s.expect" "%t"

// A statement that merged a refining statement with an inherited one lost the inherited label. If the refining module
// declared the label again at another place, "old@L" and "reveal L" in the inherited code referred to that place.

module X {
  lemma Lem(a: int, b: int)
    requires b == a + 1
    ensures b - a == 1
  { }
}

abstract module A {
  import opened X
  class C {
    var f: int
  }
  method Block(c: C) modifies c {
    label L: {
      c.f := c.f + 1;
    }
    Lem(old@L(c.f), c.f);
  }
  method If(c: C) modifies c {
    label L: if true { c.f := c.f + 1; }
    Lem(old@L(c.f), c.f);
  }
  method IfStar(c: C) modifies c {
    label L: if * { c.f := c.f + 1; } else { c.f := c.f + 1; }
    Lem(old@L(c.f), c.f);
  }
  method While(c: C) modifies c {
    var n := c.f + 1;
    label L: while c.f < n
      invariant c.f <= n
    { c.f := c.f + 1; }
    Lem(old@L(c.f), c.f);
  }
  method TwoLabels(c: C) modifies c {
    label K:
    label L:
    c.f := c.f + 1;
    Lem(old@L(c.f), c.f);
  }
}

// Each postcondition is wrong, since the inherited body increments c.f.
module B refines A {
  method Block... ensures c.f == old(c.f) {
    label L: { }
    label L: if true { }  // error: label L is already declared
  }
  method If... ensures c.f == old(c.f) {
    if ... { }
    label L: if true { }  // error
  }
  method IfStar... ensures c.f == old(c.f) {
    if true { } else { }
    label L: if true { }  // error
  }
  method While... ensures c.f == old(c.f) {
    ...;
    while ... { }
    label L: if true { }  // error
  }
  method TwoLabels... {
    label K: assert true;
    label L: if true { }  // error
  }
}

abstract module AssertA {
  predicate P()
  predicate Q()
  method M() requires P() && Q() {
    assert L: P();
    assert P() by { reveal L; }
  }
}

module AssertB refines AssertA {
  method M... {
    assert ...;
    assert L: Q();  // error: label L is already declared
  }
}
