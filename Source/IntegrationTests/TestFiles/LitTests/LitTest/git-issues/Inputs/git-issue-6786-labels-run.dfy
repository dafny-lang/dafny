// Correct refinements, for ../git-issue-6786-labels.dfy. The merged statements keep the labels that inherited code uses,
// whether or not the refining module repeats them.
abstract module A {
  class C {
    var f: int
    constructor() { f := 0; }
  }
  predicate P(x: int) { x == 1 }
  method Block(c: C) modifies c
    ensures c.f == old(c.f) + 1
  {
    label L: {
      c.f := c.f + 1;
    }
    assert old@L(c.f) + 1 == c.f;
  }
  method If(c: C) modifies c
    ensures c.f == old(c.f) + 1
  {
    label L: if * { c.f := c.f + 1; } else { c.f := c.f + 1; }
    assert old@L(c.f) + 1 == c.f;
  }
  method Break() returns (r: int)
    ensures r == 1
  {
    r := 0;
    label L: while true
      invariant r == 0
      decreases 1 - r
    {
      r := 1;
      break L;
    }
  }
  method Reveal(x: int) requires x == 1 {
    assert L: P(x);
    assert P(x) by { reveal L; }
  }
}

module B refines A {
  method Block... { label L: { ghost var before := c.f; ...; assert c.f == before + 1; } }
  method If... { label M: if c.f == 0 { ...; } else { ...; } assert old@M(c.f) == old@L(c.f); }
  method Break... { ...; while ... { ...; } }
  method Reveal... { assert ...; assert P(x) by { reveal L; } }
}

method Main() {
  var c := new B.C();
  B.Block(c);
  B.If(c);
  var r := B.Break();
  B.Reveal(1);
  print c.f, " ", r, "\n";
}
