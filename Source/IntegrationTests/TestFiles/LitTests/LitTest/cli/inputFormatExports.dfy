// RUN: %tobinary %s > %t.dbin
// RUN: ! %verify --check-source-location-consistency --input-format Binary --stdin < %t.dbin > %t
// RUN: %diff "%s.expect" "%t"
// RUN: ! %verify %s > %t.source
// RUN: %diff "%s.expect" "%t.source"

module Library {
  export provides One reveals Two
  export Signatures provides One, Two
  export Everything extends Signatures reveals One, Two, Counter, Counter.Get

  function One(): int { 1 }
  function Two(): int { 2 }

  class Counter {
    function Get(): int { 3 }
  }
}

module DefaultClient {
  import Library

  method M() {
    assert Library.Two() == 2;
    assert Library.One() == 1; // error: the default export set only provides One
  }
}

module SignaturesClient {
  import L = Library`Signatures

  method M() {
    assert L.Two() == 2; // error: Signatures only provides Two
  }
}

module EverythingClient {
  import opened Library`Everything

  method M(c: Counter) {
    assert One() + Two() == c.Get();
  }
}
