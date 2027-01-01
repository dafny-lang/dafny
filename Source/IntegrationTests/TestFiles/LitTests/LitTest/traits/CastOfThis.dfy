// RUN: %exits-with 4 %verify --general-traits=full "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// Dafny translates a trait's specifications, and predicates it unfolds, for a "this" of each type that extends it.

module Overrides {
  trait Parent {
    function F(): int
      ensures this is Class ==> (this as Class).x == (this as Class).x
      ensures this is Bits ==> (this as Bits) as int == (this as Bits) as int
      ensures this is Abstract ==> Id(this as Abstract) == Id(this as Abstract)
  }

  class Class extends Parent {
    const x: int
    function F(): int { 0 }
  }
  newtype Float extends Parent = x: fp64 | true witness * {
    function F(): int { 0 }
  }
  newtype Bits extends Parent = bv8 {
    function F(): int { 0 }
  }
  type Abstract extends Parent {
    function F(): int { 0 }
  }
  function Id(a: Abstract): Abstract { a }
}

module Unfolding {
  trait Parent {
    predicate P() { this is Data ==> (this as Data).x == (this as Data).x }
  }

  datatype Data extends Parent = Data(x: int)
  class Class extends Parent { }

  method M(c: Class) {
    assert c.P();
  }
}

module TypeTests {
  trait Parent {
    function F(): int
      ensures this is Class ==> (this as Class).x >= 0
  }

  class Class extends Parent {
    const x: nat
    function F(): int { 0 }
  }
  datatype Data extends Parent = Data {
    function F(): int { 0 }
  }
}

module Equality {
  trait Parent {
    lemma L(c: Class, d: Data<int>)
      requires this != c
      requires this == d ==> false
  }

  class Class extends Parent {
    lemma L(c: Class, d: Data<int>) { }
  }
  codatatype Data<X> extends Parent = Data {
    lemma L(c: Class, d: Data<int>) { }
  }
  newtype Int extends Parent = int {
    lemma L(c: Class, d: Data<int>) { }
  }
  codatatype Other extends Parent = Other {
    lemma L(c: Class, d: Data<int>) requires false { } // error: an Other is neither c nor d
  }
}

module CastsToTrait {
  trait Parent { }
  newtype Int extends Parent = int
  newtype Real extends Parent = real

  method M(i: Int, r: Real) {
    assert (i as Parent) as Int == i;
    assert (r as Parent) as Real == r;
    assert false; // error
  }
}
