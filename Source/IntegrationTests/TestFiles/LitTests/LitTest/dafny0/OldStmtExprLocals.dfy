// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// Locals of statements inside old@L hold current-state values, which need not be allocated at L

class C { var f: int }
datatype D = D(x: C)
predicate P(y: C) { true }

method SuchThat(d: C) {
  label L:
  var c := new C;
  ghost var b := old@L(assert false by { var y: C :| y == c; } d.f); // error
}

method Pattern(d: C) {
  label L:
  var c := new C;
  ghost var b := old@L(assert false by { var (y, z) := (c, 0); } d.f); // error
}

method BindingGuard(d: C) {
  label L:
  var c := new C;
  ghost var b := old@L(assert true by { if y: C :| y == c && P(y) { assert false; } } d.f); // error
}

method Match(d: C) {
  label L:
  var c := new C;
  ghost var b := old@L(assert false by { match D(c) { case D(y) => assert false; } } d.f); // error
}

method WellFormedness(d: C) {
  label L:
  var c := new C;
  ghost var b := old@L(assert true by { var y: C :| y == c && var z := 10 / (if y == c then 0 else 1); true; } d.f); // error: division by zero
}

method AllocatedAtL(d: C) {
  label L:
  ghost var b := old@L(assert true by { var y: C :| y == d; assert allocated(y); } d.f);
}
