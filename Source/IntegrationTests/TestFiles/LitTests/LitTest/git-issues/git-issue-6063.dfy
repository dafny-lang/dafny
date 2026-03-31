// RUN: %verify "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// None of x, f and G needs a definite-assignment check.

method M() {
  var x := 3;
  assert assigned(x);
}

class C {
  var f: int
  function G(): int { 1 }

  constructor () {
    assert assigned(f) && assigned(G);
  }
}
