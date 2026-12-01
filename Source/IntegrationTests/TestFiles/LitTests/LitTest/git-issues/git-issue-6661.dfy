// RUN: %testDafnyForEachResolver "%s"

module A {
  datatype D = X | Y
  method M(d: D) {
    match d
    case e: D =>
  }
}

module B refines A { }
