// RUN: %testDafnyForEachResolver --expect-exit-code=2 "%s"

module X {
  const Imported := 1
  function Function(): int { 1 }
  ghost function Frame(): set<object> { {} }
  class Class {
    static function F(): int { 1 }
  }
  datatype Datatype = D {
    static function F(): int { 1 }
  }
  class Switched {
    static function F(): int { 1 }
  }
}

module Switched {
  class Switched {
    static function F(): int { 2 }
  }
}

abstract module A {
  import opened X

  datatype Color = Red | Green
  const Constant := 1
  const PatternConstant := 5
  const StaticPattern := 5
  const Spec := 1
  const Result := 1
  function Refined(p: (Color, int)): int
    ensures assert true by { var y := p.1; assert y == p.1; } Refined(p) == 1
  function NamesResult(): int
    ensures Result == 1
  ghost predicate Framed()
    reads Frame()
  { true }

  trait Trait {
    function Overridden(): int
      ensures Overridden() == 1
  }

  trait Derived extends Trait {
    method NotCaptured() returns (r: int)
      ensures r == 1
    {
      r := Overridden();
    }
  }

  class C {
    function Specified(): int
      ensures Specified() == Spec

    method Captured(n: int) returns (r: int)
      ensures r == 1
    {
      r := Constant;
      var x := Constructor;
      r := Class.F() * Datatype.F();
      var y := Switched.F();
      match n {
        case PatternConstant => r := 0;
        case _ =>
      }
      match n {
        case Pattern => r := 1;
      }
    }

    static method Static(n: int) returns (r: int) {
      match n {
        case StaticPattern => r := 0;
        case _ => r := 1;
      }
    }

    method NotCaptured(n: int, color: Color) returns (r: int)
      ensures r == 1
    {
      r := Imported + Refined((Red, 0)) - 1;
      var c: C := this;
      match color {
        case Red => assert color == Red;
        case Green => assert color == Green;
      }
      match n {
        case Imported =>
        case m => assert n == m;
      }
    }
  }

  type Abstract {
    method Captured() returns (r: int)
      ensures r == 1
    {
      r := FromTrait;
      var p := FromParent;
    }
  }

  trait Parent {
    const FromParent := 2
  }

  const FromTrait := 1
  const FromParent := 1
  const Constructor := 1
  method Captured() returns (r: int)
    ensures r == 1
  {
    r := Function();
  }

  type Shade(==)
  method Matched(s: Shade, b: bool, q: (Shade, int)) returns (r: int)
    ensures b ==> r == 1
  {
    match (s, b) {
      case (Light, true) => r := 1;
      case _ => r := 0;
    }
    var (Dark, n) := q;
  }
}

module Y {
  trait {:termination false} HasMember {
    const FromTrait := 2
  }
}

module B refines A {
  import Y
  import opened Switched // its class Switched is an error

  function Function(): int { 2 } // error
  ghost function Frame(): set<object> { {} } // error
  class Class { // error
    static function F(): int { 2 }
  }
  datatype Datatype = D { // error
    static function F(): int { 2 }
  }
  datatype Added = Constructor // error
  datatype Shade = Light | Dark // both constructors are errors
  const Pattern := 5 // error
  function {:myattr var (Green, x) := p; x} Refined(p: (Color, int)): int { 1 } // the attribute is B's own
  function NamesResult(): (Result: int) { 1 } // error

  class Abstract extends Y.HasMember, Parent { } // its FromTrait and FromParent are errors

  trait Derived ... {
    function Overridden(): int
      ensures Overridden() == 1
    { 1 }
  }

  class C ... {
    const Constant := 2 // error
    const PatternConstant := 7 // error
    const StaticPattern := 7 // the pattern in Static is an error
    const Spec := 2 // error
    const Unused := 3
    function Specified(): int { 2 }
  }
}
