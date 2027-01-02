// RUN: %testDafnyForEachResolver "%s"

// Each constant without a definition is legal only if its type is known to have a value.

module Types {
  export Opaque provides Plain, Default
  export Revealed reveals *
  type Plain<X> = X
  type Default(0)<X(0)> = X
  type S<X(00)> = s: seq<X> | |s| == 1 ghost witness [var x: X :| true; x]
  type Any<X> = s: seq<X> | true
  datatype Wrap<X> = Wrap(x: X)
  datatype Option<X> = None | Some(x: X)
}

module Legal {
  import opened Types`Revealed
  datatype OtherConstructor = A(s: S<OtherConstructor>) | B
  datatype NoRequirement = A(s: Any<NoRequirement>)
  datatype First = First(s: S<Second>)
  datatype Second = Second(s: S<Third>)
  datatype Third = Third(s: S<Fourth>)
  datatype Fourth = Fourth(int)
  // NeedsLess gets B, which needs nothing of T
  datatype NeedsLess<T(00)> = A(t: (ghost T, int)) | B(i: int)
  datatype UsesNeedsLess = C(s: S<NeedsLess<UsesNeedsLess>>)
  // Ref<WithRef> may have a value only if WithRef does, so WithRef gets B
  class Ref<X(00)> { }
  datatype WithRef = A(r: Ref<WithRef>) | B(i: int)
  datatype Nested = Nested(w: Wrap<Option<Nested>>)
  datatype Tuple = A(t: (ghost Tuple, int)) | B
  datatype Function<X> = Function(f: int -> X)
  codatatype Stream = Stream(d: ThroughStream)
  datatype ThroughStream = ThroughStream(s: Stream)

  ghost const a: OtherConstructor
  ghost const b: NoRequirement
  ghost const c: (First, Second, Third, Fourth)
  ghost const e: Wrap<Nested>
  ghost const f: Tuple
  ghost const g: Function<Function<int>>
  ghost const h: ThroughStream
}

module Iterator {
  datatype D = A(d: D) | B
  iterator Iter() yields (d: D) { }
}

// The types that are opaque here are transparent in module UseDatatypes.
module Datatypes {
  import opened Types`Opaque
  datatype ByDefault = A(x: Default<ByDefault>) | B(y: int)
  datatype Unknown = Unknown(x: Plain<Unknown>)
  datatype UnknownFunction = UnknownFunction(f: int -> Plain<UnknownFunction>)
  datatype Growing<X> = Growing(x: Plain<Growing<Growing<X>>>)
}

module UseDatatypes {
  import Types`Revealed
  import opened Datatypes
  const a: ByDefault
  method M() {
    var b: Unknown;
    var c: UnknownFunction;
    var d: Growing<int>;
  }
}
