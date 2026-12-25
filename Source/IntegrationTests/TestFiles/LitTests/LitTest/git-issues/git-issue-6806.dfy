// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"

// Recursive calls are not allowed in the lambdas of a default-value expression, or in the statements of a datatype's.

module InDatatype {
  class C {}

  datatype Body = Body(n: int, h: int -> int := (x: int) => F(n)) // error: mutual recursion not allowed in default values
  function F(n: int): int {
    Body(n).h(0)
  }

  datatype Requires = Requires(n: int, h: int --> int := (x: int) requires G(n) == 0 => 0) // error: mutual recursion not allowed in default values
  ghost function G(n: int): int {
    if Requires(n).h.requires(0) then 1 else 0
  }

  datatype Reads = Reads(n: int, h: int ~> int := (x: int) reads H(n) => 0) // error: mutual recursion not allowed in default values
  function H(n: int): set<C> {
    if Reads(n, x => 0).h(0) == 0 then {} else {}
  }

  datatype Stmt = Stmt(n: int, k: int := assert I(n) == I(n); 0) // error: mutual recursion not allowed in default values
  function I(n: int): int {
    Stmt(n).k
  }
}

module InFunctionOrMethod {
  class C {}

  // As outside a lambda, the calls are errors even though they decrease

  function F(n: nat, h: int -> int := (x: int) => if n == 0 then 0 else F(n - 1, y => y)): int { // error: recursion not allowed in default values
    h(0)
  }

  function G(n: nat, h: int ~> int := (x: int) reads if n == 0 then {} else H(n - 1) => 0): int // error: mutual recursion not allowed in default values
    decreases n, 0
  {
    n
  }
  function H(n: nat): set<C>
    decreases n, 1
  {
    var g := G(n, x => 0);
    {}
  }

  lemma L(n: nat, h: int -> int := (x: int) => if n == 0 then 0 else I(n - 1)) // error: mutual recursion not allowed in default values
    decreases n, 0
  {
  }
  ghost function I(n: nat): int
    decreases n, 1
  {
    L(n, x => 0);
    n
  }
}

module Allowed {
  function Fact(n: nat): nat {
    if n == 0 then 1 else n * Fact(n - 1)
  }

  datatype D = D(n: nat, h: int -> int := (x: int) => assert Fact(n) >= 0; Fact(n) + x)

  function F(n: nat, h: int -> int := (x: int) => Fact(n) + x): int {
    h(1)
  }

  method M(n: nat, h: int -> int := (x: int) => Fact(n) + x) returns (r: int)
    ensures r == h(1)
  {
    r := h(1);
  }

  method Test() {
    assert D(0).h(1) == F(0) == 2;
    var r := M(0);
    assert r == 2;
  }
}
