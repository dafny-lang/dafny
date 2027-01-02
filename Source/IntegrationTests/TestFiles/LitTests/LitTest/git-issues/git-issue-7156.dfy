// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"

class C {}

datatype List<T> = Nil | Cons(T, List<T>)

ghost predicate P(x: C) {
  true
}

ghost predicate PMap(m: map<int, C?>) {
  true
}

lemma L(x: C)
  ensures P(x) && allocated(x)
{
}

lemma LMap(m: map<int, C?>)
  ensures PMap(m) && allocated(m)
{
}

method UnsoundForallCall()
  ensures false
{
  forall x: C {
    L(x);
  }
  var c := new C;
  assert P(c); // error: c was not allocated at the forall statement
}

method UnsoundForallCallMap()
  ensures false
{
  forall m: map<int, C?> {
    LMap(m);
  }
  var c := new C;
  var m := map[1 := c];
  assert PMap(m); // error: m was not allocated at the forall statement
}

method UnsoundQuantifierInduction()
  ensures false
{
  var c := new C;
  assert map[1 := c as C?].Keys == {1};
  assert old(forall m: map<int, C?> {:induction m} :: allocated(m) && m.Keys != {1, 2});
  var m: map<int, C?> := map[1 := null, 2 := null];
  assert old(allocated(m)); // error: m was not allocated in old state
  assert m.Keys == {1, 2};
}

lemma ValidForallCall(c0: C, s: set<C>)
  requires c0 in s
{
  forall x: C {
    L(x);
  }
  assert P(c0);

  forall x | x in s {
    L(x);
  }
  assert P(c0);
}

ghost predicate AllTrue(xs: List<C>, f: C -> bool) {
  match xs
  case Nil => true
  case Cons(x, tail) => f(x) && AllTrue(tail, f)
}

lemma ValidListInduction(f: C -> bool)
  requires forall x: C :: f(x)
  ensures forall ys: List<C> {:induction ys} :: AllTrue(ys, f)
{
}
