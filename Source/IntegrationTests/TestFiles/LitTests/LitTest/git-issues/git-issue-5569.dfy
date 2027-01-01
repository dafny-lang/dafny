// RUN: %testDafnyForEachCompiler "%s" -- --type-system-refresh --general-traits=datatype

trait T extends W {}

// C is declared after T but before U, T's parent W and W's parent Z, and D before V
class C extends T, U {
  constructor () {}
}

module M {
  trait U {}
}

// U moves before C, not again before E, and M's U stays in M
@AssumeCrossModuleTermination
class E extends U, M.U {}

datatype D extends V = D

trait U extends object {}

trait V {}

trait W extends Z {}

trait Z {}

abstract module A {
  trait X {}
}

// The declarations copied from A, such as X, come after B's own
module B refines A {
  class Y extends X {}
}

method Main() {
  var o: object := new C();
  print o is U, "\n";
}
