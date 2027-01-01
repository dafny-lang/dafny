// RUN: %exits-with 4 %verify --allow-deprecation "%s" > "%t"
// RUN: %exits-with 4 %build --allow-deprecation "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"

// Every iteration of the loops in A yields, so they may go on forever.
module A {
  iterator Zeros() yields (x: nat) {
    while * { yield 0; }
  }

  iterator Ones() yields (x: nat) {
    while { case true => yield 1; }
  }

  iterator Twos() yields (x: nat)
    ensures |xs| == 2
}

module NewPostcondition refines A {
  iterator Zeros ...
    yield ensures x == 1 // error
}

module NewBody refines A {
  iterator Zeros ... {
    while ... { assert |xs| == 0; } // error
  }

  iterator Twos ... { yield 2; } // error
}

abstract module AbstractImport {
  import X : A
}
