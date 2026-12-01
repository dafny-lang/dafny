// RUN: %testDafnyForEachResolver "%s"

module A {
  datatype D = X | Y
  method M(d: D) {
    match d
    case X => var a := new D[10];
    case Y =>
  }
}

module B refines A { }
