// RUN: %testDafnyForEachCompiler "%s" -- --type-system-refresh=true --general-newtypes=true

// The new resolver types `ms[b := 1]` as `multiset<B>`, `s + x` and `x + s` as `seq<A>` and `s + y` as `seq<B?>`, and
// `x + y` has neither operand's type. In C#, `m as multiset<P>` keeps the static type of `m`. The legacy resolver
// rejects `m as multiset<P>`, `x as seq<P>` and newtypes based on collection types.

trait P extends object { }
class A extends P { constructor() { } }
class B extends P { constructor() { } }
datatype W<+T> = W(x: int)

newtype Short<+T> = s: seq<T> | |s| <= 5
newtype Few<+T> = s: set<T> | |s| <= 5
newtype Bag<+T> = s: multiset<T> | |s| <= 5
newtype Ids<+T> = s: set<W<T>> | true

method Main() {
  var a := new A();
  var b := new B();
  var t: seq<P> := [a];
  var ms := multiset(t);
  var s := seq(1, _ => a as P);
  var x: seq<A> := [a];
  var y: seq<B?> := [b];
  var m: multiset<A> := multiset{a};
  print |ms[b := 1]|, " ", |ms[b := 1][b := 2]|, " ", |s + x|, " ", |x + s|, " ", |s + y|, " ", |(m as multiset<P>)[b := 2]|, " ", |x + y|, "\n"; // 2 3 2 2 2 3 2
  print |map[x := 5] - {x as seq<P>}|, "\n"; // 0
  Newtypes([a], [a, a], {a}, {a}, multiset{a}, multiset{a, a}, {W(1)}, {W(1), W(2)});
}

method Newtypes(s: Short<A>, t: Short<P>, f: Few<A>, g: Few<P>, m: Bag<A>, n: Bag<P>, x: Ids<A>, y: Ids<P>) {
  print s <= t, " ", s < t, " ", f <= g, " ", f < g, "\n"; // true true true false
  print m <= n, " ", m < n, " ", x <= y, " ", x < y, "\n"; // true true true true
}
