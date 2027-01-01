// RUN: %testDafnyForEachCompiler "%s"

// Java has a file nat.java for the predefined type
datatype Nat = Z | S(pred: Nat)

module M {
  class c {
    constructor () {}
    const x := 1
  }
  class C {
    constructor () {}
    const x := 2
  }
  trait t { function F(): int { 3 } }
  trait T { function F(): int { 4 } }
  class D extends t { constructor () {} }
  class E extends T { constructor () {} }
  type s = x: int | x > 4 witness 5
  type S = x: int | x > 5 witness 6
  newtype n = x: int | x > 6 witness 7
  newtype N = x: int | x > 7 witness 8
  datatype constructors = a(x: int) | A(x: int) | b(x: int)
  datatype Finite = q | Q
}

replaceable module R {
  class k { constructor () {} const x := 9 }
  class K { constructor () {} const x := 10 }
}
module RImpl replaces R {}

method Default<X(0)>() {
  var x: X := *;
  print x, " ";
}

method Main() {
  print S(Z), "\n";
  var c := new M.c();
  var C := new M.C();
  var o: object := C;
  print c.x, " ", C.x, " ", o is M.c, "\n";
  var t: M.t := new M.D();
  var T: M.T := new M.E();
  print t.F(), " ", T.F(), "\n";
  Default<M.s>();
  Default<M.S>();
  Default<M.n>();
  Default<M.N>();
  print "\n", [M.a(1), M.A(2), M.b(3)], " ", M.A(2).a?, " ", M.a(4).x, M.A(5).x, "\n";
  print forall f: M.Finite :: f.q? || f.Q?, "\n";
  var k := new R.k();
  var K := new R.K();
  print k.x, " ", K.x, "\n";
}
