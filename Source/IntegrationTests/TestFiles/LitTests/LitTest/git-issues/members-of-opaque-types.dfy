// RUN: %exits-with 2 %resolve "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

module M {
  export Opaque provides T
  export reveals T
  type T(==)<X(==)> = X
}

module Library {
  import M`Opaque
  datatype D = D(x: M.T<int>)
  type Subset = s: seq<M.T<int>> | true
  newtype Seq = s: seq<M.T<int>> | true
  function F(x: M.T<int>): M.T<int> { x }
  method Copy(x: M.T<int>) returns (y: M.T<int>) { y := x; }
  datatype Outcome = Failure | Success {
    predicate IsFailure() { Failure? }
    function PropagateFailure(): Outcome { this }
  }
  method Try() returns (o: M.T<Outcome>)
}

module SeesDefinition {
  import M
  import Library

  method Client(d: Library.D, s: Library.Subset, n: Library.Seq) returns (r: int) requires |n| > 0 {
    r := d.x;
    var D(x) := d;
    r := x + match d case D(y) => y + 1;
    var e := Library.D(3);
    var t: seq<int> := s;
    r := n[0] + Library.F(4);
    var u := n as seq<int>;
    var v := n[0 := 5];
    var w: multiset<int> := multiset(n);
    var f: int -> int := Library.F;
    r := Library.Copy(5);
  }

  method Failures() returns (o: Library.Outcome) {
    :- Library.Try();
    o := Library.Success;
  }
}

module SeesOpaqueType {
  import M = M`Opaque
  import Library

  method Client(d: Library.D) returns (r: int) {
    r := d.x; // error: M.T<int> is opaque here
  }

  method Call() returns (r: int) {
    r := Library.Copy(5); // error (twice): M.T<int> is opaque here
  }
}
