// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"

method OutParameter() returns (r: int) {
  r := 0;
  assert L: r == 0;
  r := 1;
  reveal L;
  assert false; // error
}

ghost method AssignedLocalAndOutParameter<T>(a: T) returns (x: T) {
  var y: T;
  if !assigned(x) && !assigned(y) {
    assert L: !assigned(x) && !assigned(y);
    x, y := a, a;
    reveal L;
    assert false; // error
  }
  x := a;
}

opaque ghost predicate P() { true }

ghost method RevealedAssigned<T>(a: T) returns (x: T) {
  x := a;
  assert L: assigned(x) ==> P() by { reveal P(); }
  reveal L;
  assert P();
}
