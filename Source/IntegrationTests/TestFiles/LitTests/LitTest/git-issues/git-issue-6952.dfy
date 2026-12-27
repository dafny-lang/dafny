// RUN: %testDafnyForEachResolver --expect-exit-code=2 "%s"

module X {
  const Imported := 1
  function Function(): int { 1 }
  class Class {
    static function F(): int { 1 }
  }
  datatype Datatype = D {
    static function F(): int { 1 }
  }
}

abstract module A {
  import opened X

  datatype Color = Red | Green
  const Constant := 1
  function Refined(): int
    ensures Refined() == 1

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
    method Captured(n: int) returns (r: int)
      ensures r == 1
    {
      r := Constant;
      var x := Constructor;
      r := Class.F() * Datatype.F();
      match n {
        case Pattern => r := 1;
      }
    }

    method NotCaptured(n: int, color: Color) returns (r: int)
      ensures r == 1
    {
      r := Imported + Refined() - 1;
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
    }
  }

  const FromTrait := 1
  const Constructor := 1
  method Captured() returns (r: int)
    ensures r == 1
  {
    r := Function();
  }
}

module Y {
  trait {:termination false} HasMember {
    const FromTrait := 2
  }
}

module B refines A {
  import Y

  function Function(): int { 2 } // error
  class Class { // error
    static function F(): int { 2 }
  }
  datatype Datatype = D { // error
    static function F(): int { 2 }
  }
  datatype Added = Constructor // error
  const Pattern := 5 // error
  function Refined(): int { 1 }

  class Abstract extends Y.HasMember { } // its FromTrait is an error

  trait Derived ... {
    function Overridden(): int
      ensures Overridden() == 1
    { 1 }
  }

  class C ... {
    const Constant := 2 // error
    const Unused := 3
  }
}
