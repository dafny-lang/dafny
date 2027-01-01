// RUN: %exits-with 2 %resolve "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

module M {
  export Opaque provides T
  export reveals T
  type T<X> = X
}

module Library {
  import M`Opaque
  datatype D = D(x: M.T<int>)
  type Subset = s: seq<M.T<int>> | true
  newtype Seq = s: seq<M.T<int>> | true
  newtype NI = x: M.T<int> | true witness *
  newtype NO = x: M.T<ORDINAL> | true
  function F(x: M.T<int>): M.T<int> { x }
  const G := F
  datatype Outcome = Failure | Success {
    predicate IsFailure() { Failure? }
    function PropagateFailure(): Outcome { this }
  }
  method Try() returns (o: M.T<Outcome>)
}

module Provider {
  export provides N, M, Const, G, H, Q reveals E, NQ
  import M`Opaque
  newtype N = x: M.T<seq<int>> | true
  datatype E = E(n: N)
  type Const<X> = int
  function G(): Const<M.T<int>> { 0 }
  function H(x: Const<M.T<int>>): int { x }
  type Q<A> = seq<bool>
  newtype NQ = s: Q<M.T<int>> | true
}

module SeesDefinition {
  import M
  import Library
  import Provider

  method Client(d: Library.D, s: Library.Subset, n: Library.Seq, i: Library.NI) returns (r: int) {
    r := d.x;
    var D(x) := d;
    r := x + match d case D(y) => y + 1;
    var t: seq<int> := s;
    r := n[0] + Library.F(4);
    var u := n as seq;
    var re := i as real;
    var bv := i as bv8;
    var v := n[0 := 5];
    var w: multiset<int> := multiset(n);
    var f: int -> int := Library.F;
    var g: int -> int := Library.G;
    r := Provider.H(Provider.G());
  }

  method Failures() returns (o: Library.Outcome) {
    :- Library.Try();
  }
}

module SeesDefinitionOfHiddenBases {
  import M
  import Library
  import Provider

  method Conversions(e: Provider.E, o: Library.NO, q: Provider.NQ) {
    var z := e.n as seq<int>; // error: Provider.N is only provided here
    var w := o as ORDINAL; // error: no newtype can be based on ORDINAL, so NO keeps its abstract base
    var m: multiset<int> := multiset(q); // error: the elements are bools
  }
}

module SeesAbstractType {
  import M = M`Opaque
  import Library

  method Client(d: Library.D) returns (r: int) {
    r := d.x; // error: M.T<int> is abstract here
  }
}
