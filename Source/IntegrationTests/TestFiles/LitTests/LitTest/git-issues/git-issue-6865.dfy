// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"

method OutParameter() returns (r: int) {
  r := 0;
  assert L: r == 0;
  r := 1;
  reveal L;
  assert r == 1;
  assert false; // error
}

method Local() {
  var r := 0;
  assert L: r == 0;
  r := 1;
  reveal L;
  assert false; // error
}

method Unchanged(x: int) returns (r: int, s: int)
  requires x == 3
  ensures r == 3
{
  r := x;
  assert L: r == 3;
  s := 1;
  reveal L;
}

method SavedValue(x: int) returns (r: int)
  requires x == 3
{
  r := x;
  var saved := r;
  assert L: r == 3 && r == x;
  r := 1;
  reveal L;
  assert saved == 3;
}

ghost method AssignedOutParameter<T>(a: T) returns (x: T) {
  if !assigned(x) {
    assert L: !assigned(x);
    x := a;
    reveal L;
    assert false; // error
  }
  x := a;
}

ghost method AssignedLocal<T>(a: T) {
  var x: T;
  if !assigned(x) {
    assert L: !assigned(x);
    x := a;
    reveal L;
    assert false; // error
  }
}

ghost method StillAssigned<T>(a: T, b: bool) returns (x: T)
  requires b
{
  if b {
    x := a;
  }
  assert L: assigned(x) && x == a;
  reveal L;
  assert assigned(x) && x == a;
}
