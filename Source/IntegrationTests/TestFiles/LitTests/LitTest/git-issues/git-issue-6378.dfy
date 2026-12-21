// RUN: %testDafnyForEachResolver "%s"

module A {
  predicate P(x: int) { x == 1 }

  method SelectedTrigger() {
    assert P(1);
    var x :| P(x);
  }

  method UserTrigger() {
    assert P(1);
    var x {:trigger P(x)} :| P(x);
  }
}

module B refines A {
}
