// RUN: %testDafnyForEachCompiler "%s"

// The operands of these operators have different element types

trait P extends object { }

class A extends P {
  constructor() { }
}

class B extends P {
  constructor() { }
}

datatype W<+T> = W(x: int)

method Main() {
  var a := new A();
  var b := new B();
  Sequences([a], [a], [a, b]);
  Nested([[a]], [[a], [b]]);
  Numbers([1], [1, -1]);
  Multisets(multiset{a}, a, b);
  Multisets(multiset{}[a := 1000000000000], a, b);
  Maps(map[a := 1], map[null := 1, a := 2], {a}, {b}, {null, b});
  Wrappers([W(1)], [W(1), W(2)]);
  EqualSequences(a);
  InPlaceUpdates(multiset{a}, a, b);
}

method Sequences(s: seq<A>, t: seq<P>, u: seq<P>) {
  print s <= t, " ", s < t, " ", s <= u, " ", s < u, " ", u <= s, " ", u < s, "\n"; // true false true true false false
  print |s + t|, " ", s + t == t + s, "\n"; // 2 true
}

method Nested(s: seq<seq<A>>, t: seq<seq<P>>) {
  print s <= t, " ", s < t, " ", t <= s, "\n"; // true true false
}

method Numbers(s: seq<nat>, t: seq<int>) {
  print s <= t, " ", s < t, " ", s + t, "\n"; // true true [1, 1, -1]
}

method Multisets(s: multiset<A>, a: P, b: P) {
  var t: multiset<P> := s;
  var u := t[b := 2];
  print |u|, " ", u[a], " ", u[b], " ", |t|, "\n"; // 3 1 2 1
}

method Maps(m: map<A, int>, n: map<A?, int>, a: set<P>, b: set<P>, c: set<P?>) {
  print |m - a|, " ", |m - b|, "\n"; // 0 1
  print |n - a|, " ", |n - b|, " ", |n - c|, "\n"; // 1 2 1
}

method Wrappers(s: seq<W<A>>, t: seq<W<P>>) {
  print s <= t, " ", s < t, "\n"; // true true
}

method EqualSequences(a: A) {
  var x: seq<A> := [a];
  var y: seq<P> := [a as P];
  var s: multiset<seq<A>> := multiset{x, x};
  var t: multiset<seq<P>> := s;
  print |map[x := 5] - {y}|, " ", |t[y := 0]|, "\n"; // 0 0
}

method InPlaceUpdates(s: multiset<A?>, a: P?, b: P?) {
  var t: multiset<P?> := s;
  var u: multiset<P?> := s[null := 2];
  print |t[a := 2]|, " ", |t[b := 0]|, " ", |t[null := 3]|, " ", |t[null := 0]|, " ", |t[null := 3][b := 1]|, " ", |u[null := 0]|, "\n"; // 2 1 4 1 5 1
}
