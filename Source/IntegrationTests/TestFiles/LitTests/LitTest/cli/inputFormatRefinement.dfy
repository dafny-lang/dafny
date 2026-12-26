// RUN: %tobinary %s > %t.dbin
// RUN: ! %verify --check-source-location-consistency --input-format Binary --stdin < %t.dbin > %t
// RUN: %diff "%s.expect" "%t"
// RUN: ! %verify %s > %t.source
// RUN: %diff "%s.expect" "%t.source"

abstract module Counter {
  function Start(): int
  function Next(n: int): int
    ensures Next(n) > n
}

module ByOne refines Counter {
  function Start(): int { 0 }
  function Next(n: int): int { n + 1 }
}

abstract module Client {
  import C : Counter

  method Count() {
    assert C.Next(C.Start()) > C.Start();
    assert C.Next(C.Start()) == C.Start() + 1; // error: Counter does not say by how much Next counts
  }
}

module ByOneClient refines Client {
  import C = ByOne
}
