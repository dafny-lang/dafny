// RUN: %run --target js "%s" --input %S/Inputs/BoxPkg.js > "%t"
// RUN: %diff "%s.expect" "%t"

// Multi-dimensional arrays, iterators and the extern Box are JavaScript objects without an equals
// method, so they compare by identity. The extern Value defines equals, which is still used.

module {:extern "BoxPkg"} BoxPkg {
  class {:extern} Box {
    constructor {:extern} ()
  }
  type {:extern} Value(==)
  function {:extern} MakeValue(): Value
}

iterator Iter() yields (x: int) { }

method Check<T(==)>(a: T, b: T)
  requires a != b
{
  var s := {a};
  assert a in s && b !in s;
  print a in s, " ", b in s, "\n";
}

method Main() {
  var a := new int[1, 1];
  var b := new int[1, 1];
  Check(a, b);
  var i := new Iter();
  var j := new Iter();
  Check(i, j);
  var x := new BoxPkg.Box();
  var y := new BoxPkg.Box();
  Check(x, y);
  var v := BoxPkg.MakeValue();
  var w := BoxPkg.MakeValue();
  assert w in {v};
  print w in {v}, "\n";
}
