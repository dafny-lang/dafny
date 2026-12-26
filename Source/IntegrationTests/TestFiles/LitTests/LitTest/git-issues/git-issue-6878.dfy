// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"

class C<T> {
  var f: T
  var g: T

  ghost constructor Assigned(a: T) {
    if !assigned(f) {
      assert L: !assigned(f);
      f := a;
      reveal L;
      assert false; // error
    }
    f := a;
    g := a;
  }

  ghost constructor Nested(a: T) {
    if !assigned(f) {
      assert L: var x := 3; x == 3 && !assigned(f);
      f := a;
      reveal L;
      assert false; // error
    }
    f := a;
    g := a;
  }

  ghost constructor AfterNew(a: T) {
    var unassigned := !assigned(f);
    assert L: unassigned ==> !assigned(f);
    f, g := a, a;
    new;
    reveal L;
    assert !unassigned; // error
  }

  ghost constructor TwoFields(a: T, b: bool)
    requires b
  {
    if b {
      f := a;
    }
    assert L: assigned(f);
    assert M: b ==> assigned(f) || assigned(g);
    g := a;
    reveal L, M;
    assert assigned(f) && assigned(g);
  }

  ghost constructor OtherField(a: T) {
    f := a;
    assert L: assigned(f);
    reveal L;
    assert assigned(g); // error
    g := a;
  }
}
