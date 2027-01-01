// RUN: %testDafnyForEachResolver --expect-exit-code=2 "%s"

module ExpectStatements {
  const Constant: nat := expect false; -1 // error
  class Class { ghost const Instance: int := assert true by { expect true; } 3 } // error

  function DefaultValue(x: int := expect true; 3): int { x } // error
  datatype DefaultField = DefaultField(x: int := expect true; 3) // error
  type Constraint = x: int | expect true; x == 0 // error
  type Witness = x: int | x == 3 witness expect true; 3 // error
  newtype NewtypeConstraint = x: int | expect true; x == 0 // error
  newtype NewtypeWitness = x: int | x == 3 ghost witness expect true; 3 // error
}

// In its own module, because this error would hide those above
module Nontermination {
  const InfiniteLoop: int := assert true by { while true decreases * { } } 3 // error
}

module AssignSuchThat {
  class C { var f: int  ghost const G: int := assert true by { f :| assume f > 0; } 0 } // error
}
