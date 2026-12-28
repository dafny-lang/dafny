// RUN: %exits-with 4 %verify --type-system-refresh --general-newtypes --general-traits=full "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// The specification of a trait applies to every type that implements the trait. So, a cast like "this as Class" is also
// translated for a "this" of a type that is unrelated to Class.

module Overrides {
  trait Parent {
    function F(): int
      ensures this is Class ==> (this as Class).x == (this as Class).x
      ensures this is Data ==> (this as Data).x == (this as Data).x
      ensures this is Int ==> (this as Int) as int == (this as Int) as int
      ensures this is Bool ==> (this as Bool) as bool || !((this as Bool) as bool)
      ensures this is Float ==> ((this as Float) as fp64).IsNaN || !((this as Float) as fp64).IsNaN
      ensures this is Bits ==> (this as Bits) as int == (this as Bits) as int
      ensures this is Abstract ==> Id(this as Abstract) == Id(this as Abstract)
  }

  class Class extends Parent {
    const x: int
    function F(): int { 0 }
  }
  datatype Data extends Parent = Data(x: int) {
    function F(): int { 0 }
  }
  newtype Int extends Parent = int {
    function F(): int { 0 }
  }
  newtype Bool extends Parent = bool {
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

module Postconditions {
  trait Parent {
    function F(): int
      ensures this is Data ==> F() == (this as Data).x
  }
  datatype Data extends Parent = Data(x: int) {
    function F(): int { 0 } // error: postcondition of Parent.F
  }
}

module Frames {
  trait Parent {
    method M(c: Class)
      modifies if this is Class then {this as Class} else {}
  }
  class Class extends Parent {
    var x: int
    method M(c: Class)
      modifies this
    {
      x := 0;
    }
  }
  datatype Wrong extends Parent = Wrong {
    method M(c: Class)
      modifies c // error: modifies more than Parent.M
    {
      c.x := 0;
    }
  }
}

module Calls {
  trait Parent {
    predicate P() { this is Data ==> (this as Data).x == 3 }
    method M() requires P() { }
  }
  datatype Data extends Parent = Data(x: int)
  class Class extends Parent { }

  method Use(d: Data, c: Class) {
    c.M(); // error: Dafny does not know that no value is both a Class and a Data
    d.M(); // error: d.x may differ from 3
  }
}

module CastsToTrait {
  trait Parent { }
  newtype Int extends Parent = int
  newtype Bits extends Parent = bv8
  newtype Seq extends Parent = seq<int>
  type Abstract extends Parent
  class Class extends Parent { }

  method M(i: Int, b: Bits, s: Seq, a: Abstract, c: Class) {
    assert (i as Parent) as Int == i;
    assert (b as Parent) as Bits == b;
    assert (s as Parent) as Seq == s;
    assert (a as Parent) as Abstract == a;
    assert (c as Parent) as Class == c;
    assert false; // error
  }
}
