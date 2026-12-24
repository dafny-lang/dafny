// NONUNIFORM: Rust-specific tests
// RUN: %baredafny run --target=rs "%s" --enforce-determinism > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %baredafny run --target=rs --raw-pointers --enforce-determinism "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

datatype D = D(value: int)

class Y {
  var c: int
  ghost var Repr: set<object>
  const d: D
  constructor(c: int) ensures this.c == c && d.value == c {
    this.c := c;
    if c == 1 {
      this.d := D(1);
    } else {
      this.d := D(c);
    }
    this.Repr := {this};
  }

  constructor Two() ensures c == 2 == d.value {
    this.c := 2;
    this.d := D(c);
    this.Repr := {this};
  }
}

datatype FunWrap<!T, +R> = FunWrap(
  fn: int -> Tuple2<T, R>)

datatype Tuple2<+A, +B> = Tuple2(A, B)

class Thunk {
  var f: () -> int
  constructor() {
    f := () => 1;
  }
}

method Main() {
  var x := new Y(3);
  var y := new Y.Two();
  expect x.c == 3;
  expect y.c == 2;
  var z := ([1], [2]);
  var w := z.0;
  var fw := FunWrap<Y, Y>.FunWrap((z: int) => Tuple2(x, y));
  var fx: FunWrap<Y, object> := fw;
  var t := new Thunk();
  expect t.f() == 1;
  print "Everything is ok.";
}