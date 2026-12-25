// RUN: %testDafnyForEachResolver "%s"

module Library {
  export provides Counter, Counter.Get, Shape, Shape.Area

  class Counter {
    function Get(): int { 3 }
  }

  trait Shape extends object {
    function Area(): int
  }
}

module Client {
  import Library

  method M(c: Library.Counter, s: Library.Shape) returns (x: int) {
    x := c.Get() + s.Area();
  }
}
