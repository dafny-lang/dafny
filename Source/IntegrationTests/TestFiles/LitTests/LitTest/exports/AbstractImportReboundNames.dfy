// RUN: %exits-with 2 %verify "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

module X {
  type T = x: int | x < 100 witness 0
  const N := 3
}

module O {
  module P {
    type T = x: int | x == 7 witness 7
    const N := 7
  }
}

// An abstract import doesn't see the alias P, so P would refer to O.P
module HiddenAlias {
  import opened O
  import P = X
  export provides c, F, O
  const c: P.T := 3 // error
  function F(): int ensures F() == P.N { P.N } // error
}

// An abstract import doesn't see N, so the pattern N would be a new variable
module HiddenConstInPattern {
  export provides F
  const N := 3
  function F(x: int): int
    requires x == 0 || x == 3
    ensures F(x) == match x { case 0 => 1 case N => 7 } // error
  {
    if x == 0 then 1 else 7
  }
}

abstract module Y {
  const N: int
}

abstract module YO {
  import P : Y
}

// Two abstract imports of the same module are different from each other
abstract module HiddenAbstractImport {
  import opened YO
  import P : Y
  export provides F, YO
  function F(): int ensures F() == P.N { P.N } // error
}

abstract module NoReboundNames {
  import opened O
  import P = O.P // hidden, but P then refers to the same module
  import Q : YO
  export provides c, F, M, O, Q reveals It
  const c: P.T := 7
  function F(x: int): int ensures F(x) == match x { case 0 => Q.P.N case y => y } {
    if x == 0 then Q.P.N else x
  }
  iterator It() {}
  method M(it: It) requires it.Valid()
}

abstract module M {
  import A : HiddenAlias
  import B : HiddenConstInPattern
  import C : HiddenAbstractImport
  import D : NoReboundNames
  lemma Test() ensures A.c == 7 && A.F() == 7 {
    var x: int := A.c;
  }
}
