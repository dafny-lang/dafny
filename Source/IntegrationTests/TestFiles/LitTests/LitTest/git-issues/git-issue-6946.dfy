// RUN: %testDafnyForEachResolver --expect-exit-code=2 "%s"

module A {
  method M() returns (r: int)
    ensures r == 1
  {
    var x: int :| x == 1;
    r := x;
  }
  class C {
    var f: int
    const k: int
    constructor ()
      ensures k == 1
    {
      k := 1;
    }
    method N()
      modifies this
      ensures f == 1
    {
      f := 1;
    }
  }
  class Cell {
    var v: int
  }
  method Q(c: Cell)
    modifies c
  {
  }
}

module B refines A {
  method M() returns (r: int) {
    var x := 1;
    x := 2; // error: x is a variable of A
    var y := 1;
    y := 2;
  }
  class C ... {
    ghost var f: int
    ghost var g: int
    ghost const k: int
    constructor () {
      k := 2; // error: k is a constant field of A
    }
    method N() {
      f := 2; // error: f is a field of A
      g := 2;
    }
  }
  method Q(c: Cell) {
    c.v := 2; // error: v is a field of A
  }
}

module C refines A {
  class C ... {
    ghost var f: int
  }
}

module D {
  import C
  method P(c: C.C)
    modifies c
  {
  }
}

module E refines D {
  method P(c: C.C) {
    c.f := 3; // E does not refine C
  }
}
