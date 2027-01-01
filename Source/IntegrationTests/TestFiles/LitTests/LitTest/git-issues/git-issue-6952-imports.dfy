// RUN: %testDafnyForEachResolver --expect-exit-code=2 "%s"

abstract module Interface {
  function FromAbstract(): int
    ensures FromAbstract() == 1
}

module Implementation refines Interface {
  function FromAbstract(): int { 1 }
}

abstract module SmallSeq {
  function Bits(): nat
    ensures Bits() >= 1
}

abstract module LargeSeq {
  import Small : SmallSeq
}

module Uint8Seq refines SmallSeq {
  function Bits(): nat { 8 }
}

module Uint32Seq refines SmallSeq {
  function Bits(): nat { 32 }
}

module Uint16Seq refines LargeSeq {
  import Small = Uint8Seq
}

abstract module A {
  import opened I : Interface
  import opened Large : LargeSeq
  module Nested {
    function FromNested(): int { 1 }
  }
  import opened N = Nested

  method M() returns (r: int)
    ensures r == 2 && Small.Bits() >= 1
  {
    r := FromAbstract() + FromNested();
  }
}

module B refines A {
  import opened I = Implementation
  import opened Large = Uint16Seq
  import Small = Large.Small // the module that the inherited Small denotes
}

module C refines A {
  import opened I = Implementation
  import opened Large = Uint16Seq
  import Small = Uint32Seq // error
}
