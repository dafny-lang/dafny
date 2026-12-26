// For ../git-issue-6786-labels.dfy: the ends of the merged bodies are reachable, and the inherited label has the right state.
abstract module A {
  class C {
    var f: int
  }
  method Block(c: C) modifies c {
    label L: {
      c.f := c.f + 1;
    }
  }
  method If(c: C) modifies c {
    label L: if * { c.f := c.f + 1; } else { c.f := c.f + 1; }
  }
  method While(c: C) modifies c {
    var n := c.f + 1;
    label L: while c.f < n
      invariant c.f <= n
    { c.f := c.f + 1; }
  }
}

module B refines A {
  method Block... {
    label L: { }
    assert old@L(c.f) + 1 == c.f;
    assert false;  // error
  }
  method If... {
    if true { } else { }
    assert old@L(c.f) + 1 == c.f;
    assert false;  // error
  }
  method While... {
    ...;
    while ... { }
    assert old@L(c.f) + 1 == c.f;
    assert false;  // error
  }
}
