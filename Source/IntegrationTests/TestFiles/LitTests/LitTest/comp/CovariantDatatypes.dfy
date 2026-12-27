// RUN: %testDafnyForEachCompiler "%s"

// U<P, A> is a subtype of U<P, P> in Dafny, but not in Java, so the Java code for the uses below needs casts

trait P extends object { }
class A extends P { constructor() { } }
class B extends P { constructor() { } }
datatype U<+X, +Y> = Both(x: X, y: Y) | Right(y: Y) | Neither
datatype Wrapper = Wrapper(u: U<P, P>)
datatype Numbered = Numbered(u: U<P, P>, n: int)

function Default(a: A, u: U<P, P> := Right(a)): bool { u == Right(a) }

function Y(u: U<P, P>): P requires !u.Neither? { u.y }

method Main() {
  var a := new A(); var b := new B();
  var r: U<P, A> := Right(a);
  var u: U<P, P> := Both(a, b);

  // the elements of an array display
  var arr := new U<P, P>[] [r, Right(b), u]; print arr[0].y == a, " ", arr[1].y == b, " ", arr[2].y == b, "\n";
  var seqs := new seq<U<P, P>>[] [[r], [u]]; print seqs[0][0].y == a, " ", seqs[1][0].y == b, "\n";
  var funs := new (int -> U<P, P>)[] [(i: int) => r]; print funs[0](0).y == a, "\n";

  // the branches of a conditional expression
  var f := (i: int) => if i == 0 then r else u; print f(0).y == a, " ", f(1).y == b, "\n";
  var g := (i: int) => if i == 0 then u else r; print g(0).y == b, " ", g(1).y == a, "\n";

  // the arguments of a function value
  var h: (int, U<P, P>) -> bool := (i: int, v: U<P, P>) => v == Right(a); print h(0, r), " ", h(0, u), "\n";
  var k := Y; print k(r) == a, " ", k(Right(b)) == b, "\n";
  var l: seq<U<P, P>> -> int := (s: seq<U<P, P>>) => |s|; var rs: seq<U<P, A>> := [r, r]; print l(rs), "\n";

  // the default value of a parameter
  print Default(a), "\n";

  // the arguments of a constructor; the compiled Wrapper is its only argument
  var numbered := Numbered(r, 3); print numbered.u.y == a, " ", numbered.n == 3, "\n";
  var wrapper := Wrapper(r); print wrapper.u.y == a, "\n";

  // bound variables
  print forall v: U<P, P> | v in rs :: v.y == a, " ", exists v: U<P, P> | v in rs :: v == u, "\n";
  var ys := set v: U<P, P> | v in rs :: v.y; print ys == {a}, "\n";
  var m := map v: U<P, P> | v in rs :: v.y; print m[Right(a)] == a, "\n";
  assert rs[0] in rs; var w: U<P, P> :| w in rs; print w.y == a, "\n";
  var ix := {1}; forall i, v: U<P, P> | i in ix && v in rs { arr[i] := v; } print arr[1].y == a, "\n";
}
