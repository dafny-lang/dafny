// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"

class C<T> {
  var f: T

  ghost constructor Assigned(a: T) {
    if !assigned(f) {
      assert L: !assigned(f);
      f := a;
      reveal L;
      assert false; // error
    }
    f := a;
  }
}

class D<T> {
  var f: T
  var g: T

  ghost constructor TwoFieldsTwoLabels(a: T) {
    if !assigned(f) && !assigned(g) {
      assert L: !assigned(f) && !assigned(g);
      f, g := a, a;
      assert M: assigned(f) && assigned(g);
      reveal L, M;
      assert false; // error
    }
    f, g := a, a;
  }
}
