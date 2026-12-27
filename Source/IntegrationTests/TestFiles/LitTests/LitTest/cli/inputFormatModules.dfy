// RUN: %tobinary %s > %t.dbin
// RUN: ! %verify --check-source-location-consistency --input-format Binary --stdin < %t.dbin > %t
// RUN: %diff "%s.expect" "%t"
// RUN: ! %verify %s > %t.source
// RUN: %diff "%s.expect" "%t.source"

module Shapes {
  datatype Shape = Circle(r: nat) | Square(side: nat)

  function Area(s: Shape): nat {
    match s
    case Circle(r) => 3 * r * r
    case Square(side) => side * side
  }

  class Counter {
    var count: nat

    constructor ()
      ensures count == 0
    {
      count := 0;
    }

    method Increment()
      modifies this
      ensures count == old(count) + 1
    {
      count := count + 1;
    }
  }

  module Digits {
    type Digit = x: int | 0 <= x < 10
    const Largest: Digit := 9

    method Check() {
      assert Largest < 10;
      assert Largest < 9; // error
    }
  }

  module Digits.Even {
    const Eight := 8
  }
}

module Shapes.Color {
  datatype Color = Red | Green | Blue
}

module Client {
  import Shapes
  import opened Shapes.Digits
  import S = Shapes
  import opened Shapes.Color
  import E = Shapes.Digits.Even

  method Use() {
    assert Shapes.Area(Shapes.Square(side := 3)) == 9;
    var counter := new S.Counter();
    counter.Increment();
    assert counter.count == 1;
    var digit: Digit := Largest;
    assert digit == 9;
    assert E.Eight + 1 == Largest;
    var color: Color := Red;
    assert color != Blue;
    assert S.Area(S.Circle(1)) == 4; // error
  }
}
