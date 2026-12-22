// RUN: %exits-with 2 %resolve "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

module Hidden {
  export provides Id, Opaque
  type Id<X> = X
  type Opaque
}

newtype Pairs<A, B> = seq<(A, B)>
type Same<X> = Pairs<X, X>
type Sub<X> = x: X | true
type O = Hidden.Opaque

method M<Y>() {
  var a: set<Same<int -> int>>;
  var b: set<Sub<Y>>;
  var c: set<Hidden.Id<Y>>;
  var d: set<O>;
}
