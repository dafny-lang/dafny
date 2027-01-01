// RUN: %testDafnyForEachCompiler "%s"

// U<P, A> is a subtype of U<P, P> in Dafny, but not in Java, so the Java code for the uses below needs casts

trait P extends object { }
class A extends P { constructor() { } }
class B extends P { constructor() { } }
datatype U<+X, +Y> = Both(x: X, y: Y) | Right(y: Y) | Neither
datatype Wrapper = Wrapper(u: U<P, P>)
datatype Numbered = Numbered(u: U<P, P>, n: int)

function Default(a: A, u: U<P, P> := Right(a)): bool { u == Right(a) }

method Main() {
  var a := new A(); var b := new B();
  var r: U<P, A> := Right(a);
  var u: U<P, P> := Both(a, b);

  // the initial values of an array allocation
  var arr := new U<P, P>[] [r, Right(b), u]; print arr[0].y == a, " ", arr[1].y == b, " ", arr[2].y == b, "\n";

  // the branches of an if expression and the cases of a match expression
  var f := (i: int) => if i == 0 then r else u; print f(0).y == a, " ", f(1).y == b, "\n";
  var g := (v: U<P, P>) => match v case Neither => r case _ => u; print g(Neither).y == a, " ", g(u).y == b, "\n";

  // the arguments of a function value
  var h: (int, U<P, P>) -> bool := (i: int, v: U<P, P>) => v == Right(a); print h(0, r), " ", h(0, u), "\n";

  // the default value of a parameter
  print Default(a), "\n";

  // the arguments of a datatype constructor; the compiled Wrapper is just its parameter
  var numbered := Numbered(r, 3); print numbered.u.y == a, " ", numbered.n == 3, "\n";
  var wrapper := Wrapper(r); print wrapper.u.y == a, "\n";

  // a bound variable
  var rs: seq<U<P, A>> := [r, r]; print forall v: U<P, P> | v in rs :: v.y == a, "\n";
}
