// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

method AsSeq(s: seq<int>) returns (t: seq<nat>) {
  t := s as seq<nat>; // error: s may contain a negative number
}

type Singleton = s: seq<nat> | |s| == 1 witness [-1] // error: -1 is not a nat

datatype Holder<T> = Holder(t: T)

method AsHolder(h: Holder<int ~> int>) returns (g: Holder<int ~> nat>) {
  g := h as Holder<int ~> nat>; // error: h.t may return a negative number
}

datatype Shared<T> = Shared(a: array<T>)

method AsShared(s: Shared<nat>) returns (t: Shared<int>) {
  t := s as Shared<int>; // error: t.a[0] := -1 would store a negative number in an array<nat>
}

datatype List<T> = Nil | Cons(head: T, tail: List<T>)
datatype CoList<+T> = CoNil | CoCons(head: T, tail: CoList<T>)

method AsList(xs: List<nat>) returns (ys: List<int>) {
  ys := xs as List<int>; // error: the type parameter of List is not covariant
}

method AsCoList(xs: CoList<nat>) returns (ys: CoList<int>) {
  ys := xs as CoList<int>;
}

type NonZero = x: int | x != 0 witness 5
newtype Wrap<T> = x: T | true witness *
type SubWrap<T> = w: Wrap<T> | true witness *

method AsWrap(i: int) returns (w: Wrap<NonZero>) {
  w := i as Wrap<NonZero>; // error: i may be 0
}

type DefaultWrap = w: Wrap<NonZero> | true // error: the default witness 0 is not a NonZero

method Literal() returns (w: Wrap<NonZero>) {
  w := 0; // error: 0 is not a NonZero
}

class Cell {
  var w: Wrap<NonZero>
  var s: SubWrap<NonZero>
  constructor () {
    w := 5;
    s := 5;
  }
}

method FromHeap(c: Cell) {
  assert c.w as int != 0;
  assert c.s as int != 0;
}

class C { }

method Allocated(w: Wrap<C>) {
  assert allocated(w as C);
}

module Hidden {
  export provides Box
  datatype Box<T> = Box(t: T)
}

module UsesHidden {
  import Hidden

  method AsHiddenBox(b: Hidden.Box<int>) returns (c: Hidden.Box<nat>) {
    c := b as Hidden.Box<nat>; // error: b may hold a negative number
  }
}
