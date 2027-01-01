// RUN: %testDafnyForEachCompiler "%s"

// Values that were built at different type arguments are equal if their constructors and arguments are

trait P extends object { }
class A extends P { constructor() { } }
class Cell<X> { constructor() { } }
datatype Record<+X, Y> = Record(x: X, c: Cell<Y>, n: int)
datatype Pair<+X, +Y> = Pair(x: X, y: Y)
datatype List<+X> = Nil | Cons(head: X, tail: List<X>)
datatype Sink<-X> = Sink(n: int, m: int)
codatatype Stream<+X> = End | Next(head: X, tail: Stream<X>)

method Main() {
  var a := new A();
  var b := new A();
  var p: P := a;
  var c := new Cell<int>();

  var ra: Record<A, int> := Record(a, c, 3); var r: Record<P, int> := ra;
  print r == Record(p, c, 3), " ", r in {Record(p, c, 3)}, " ", r == Record(p, c, 4), "\n";

  var la: List<A> := Cons(a, Nil); var l: List<P> := la;
  print l == Cons(p, Nil), " ", l.tail == Nil, " ", l == Nil, "\n";

  var sp: Sink<P> := Sink(1, 2); var s: Sink<A> := sp;
  print s == Sink(1, 2), "\n";

  var ea: Stream<A> := End; var e: Stream<P> := ea;
  print e == End, "\n";

  var ta: (A, int) := (a, 3); var t: (P, int) := ta;
  print t == (p, 3), "\n";

  var ap, pa, other := Pair(a, p), Pair(p, a), Pair(p, b);
  Collections([ap], [pa]);
  Collections([ap], [other]);
  Collections([ap], [pa, other]);
}

method Collections(xs: seq<Pair<A?, P?>>, ys: seq<Pair<P?, A?>>)
  requires |ys| > 0
{
  var q0: seq<Pair<P?, P?>>, q1: seq<Pair<P?, P?>> := xs, ys;
  var xset, yset := set x | x in xs, set y | y in ys;
  var s0: set<Pair<P?, P?>>, s1: set<Pair<P?, P?>> := xset, yset;
  var m0: multiset<Pair<P?, P?>>, m1: multiset<Pair<P?, P?>> := multiset(xs), multiset(ys);
  var xmap := map x | x in xs :: 0;
  var m: map<Pair<P?, P?>, int> := xmap;
  print q0 == q1, " ", s0 == s1, " ", m0 == m1, " ";
  print ys[0] in q0, " ", ys[0] in s0, " ", ys[0] in m0, " ", ys[0] in m, "\n";
}
