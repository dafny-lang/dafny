// NONUNIFORM: Which statements a refining method inherits is decided before compilation, so one backend is enough
// RUN: %run "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

abstract module A {
  method Main() {
    print 1;
    print 2;
    print 3;
    print 4, "\n";
  }
}

module B refines A {
  // None of these statements replaces an inherited one
  method Main() {
    for i := 0 to 0 { }
    if { case true => }
    while { case false => }
    label L: assert true;
  }
}
