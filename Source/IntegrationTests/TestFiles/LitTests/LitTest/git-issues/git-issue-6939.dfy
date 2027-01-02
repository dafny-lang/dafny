// RUN: %testDafnyForEachResolver --expect-exit-code=2 "%s"

// Functions must not be stored in the heap where they can reach themselves

module Provider {
  export provides Provided
  type Provided = object -> int
}

replaceable module Replaceable {
  type Replaced
  method Put<T>(t: T)
}

module Replacement replaces Replaceable {
  import TypeParameters
  type Replaced = object -> int
  method Put<T>(t: T) { var h := new TypeParameters.Holder(t); }
}

module Fields {
  import opened Provider
  import opened Replaceable

  datatype Pack = Pack(ghost f: () ~> bool)
  datatype Wrapper = Wrapper(f: object -> int)

  class FromExport {
    const f: Provided
    constructor (f: Provided) { this.f := f; } // error
  }
  class FromReplacement {
    const f: Replaced
    constructor (f: Replaced) { this.f := f; } // error
  }
  class InVariable {
    var p: Pack
    constructor (p: Pack) { this.p := p; } // error
  }
  class InConstant {
    const w: Wrapper
    constructor (w: Wrapper) { this.w := w; } // error
  }
  class Instance<T> {
    const f: Instance<int> -> int
    constructor (f: Instance<int> -> int) { this.f := f; } // error
  }

  iterator Iterator(f: object -> int) // error
  iterator Yields() yields (p: Pack) {
    yield Pack(() => true); // error
  }
  iterator AcceptedYield() yields (f: object -> int) {
    yield o => 0;
  }

  class Cell { ghost var f: () ~> bool }
  ghost method Identity(f: () ~> bool) returns (r: () ~> bool) { r := f; }
  ghost method Call(cell: Cell, f: () ~> bool) modifies cell {
    cell.f := Identity(f); // error
  }

  method Arrays(p: Pack, matrix: array2<Pack>)
    requires matrix.Length0 == matrix.Length1 == 1
    modifies matrix
  {
    var a := new Pack[1](_ => p); // error
    var b := new Pack[] [p]; // error
    matrix[0, 0] := p; // error
  }
}

module Calls {
  import Replaceable
  method Call(f: object -> int) {
    Replaceable.Put(f); // error
  }
}

module TypeParameters {
  class Holder<T> {
    const t: T
    constructor (t: T) { this.t := t; }
  }
  class Function<A> {
    const f: A -> int
    constructor (f: A -> int) { this.f := f; }
  }
  class Outer {
    constructor Make<T>(t: T) { var h := new Holder(t); }
  }
  class Static<T> {
    static method Put(t: T) { var h := new Holder(t); }
  }
  trait Puts {
    method Put<T>(t: T)
  }
  class PutsInHolder extends Puts {
    method Put<U>(u: U) { var h := new Holder(u); }
  }
  datatype Generic<T> = Generic(t: T) {
    method Put() { var h := new Holder(t); }
  }
  trait HasPut<T> {
    method Put(t: T)
  }
  class HasPutInHolder<T> extends HasPut<T> {
    constructor () { }
    method Put(t: T) { var h := new Holder(t); }
  }
  trait Stores<T> {
    method Put(t: T) { var h := new Holder(t); }
  }
  class StoresFunctions extends Stores<object -> int> { } // error
  function ByMethod<T>(t: T): int { 0 } by method {
    var h := new Holder(t);
    return 0;
  }

  // Chain<int> leads to a Holder<int>, a Holder<(int, int)>, and so on, so the checker assumes that it leads to any Holder
  class Chain<T> {
    const next: Chain?<(T, T)>
    const holder: Holder?<T>
  }

  trait Any { }
  class HasFunction<T> extends Any {
    const f: Function?<T>
  }

  method Rejected(q: object -> int, puts: Puts) {
    var a := new Holder(q); // error
    var b := new Function<object>(o => 0); // error
    var c := new Outer.Make(q); // error
    Static<object -> int>.Put(q); // error
    puts.Put(q); // error
    Generic(q).Put(); // error
    var d := new HasPutInHolder<object -> int>(); // error
    var e := ByMethod(q); // error
    var f: (() ~> int) -> int := ByMethod; // error
    var g := new Holder((c: Chain<int>) => 0); // error
    var h := new Function((a: Any) => 0); // error: "a" may be a HasFunction<Any>
    var i := new Holder<Holder<int> -> int>((h: Holder<int>) => h.t); // fine, because this is another instance of Holder
    var j := new Function((h: Function<int>) => h.f(0)); // fine, for the same reason
  }

  method Returns(f: object -> bool) returns (o: object) {
    return new Holder(f); // error
  }

  // Each instance of this type contains a larger one
  datatype Growing<T> = End | More(t: T, next: Growing<(T, T)>)

  method Accepted(f: int -> int, growing: Growing<int -> int>, puts: Puts) {
    var a := new Holder(f);
    var b := new Holder(growing);
    var c := new Outer.Make(f);
    puts.Put(f);
    Static<int -> int>.Put(f);
    var d := new (int -> int)[1](_ => f);
  }

  method AcceptedReturn(f: int -> bool) returns (o: object) {
    return new Holder(f);
  }
}
