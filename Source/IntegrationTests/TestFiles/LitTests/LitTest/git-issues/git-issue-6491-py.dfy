// RUN: %run --target py "%s" --input %S/Inputs/BoxPkg.py > "%t"
// RUN: %diff "%s.expect" "%t"

// References compare by identity although the extern Box's __eq__ says that
// a Box equals everything, None included.
module {:extern "BoxPkg"} BoxPkg {
  class {:extern} Box {
    constructor {:extern} ()
  }
}

datatype D = D(b: BoxPkg.Box, tag: int)
datatype W = W(b: BoxPkg.Box) // compiled as just the Box

method Main() {
  var a := new BoxPkg.Box();
  var b := new BoxPkg.Box();
  assert a != b;
  print a == b, " ", a != b, "\n";
  var n: BoxPkg.Box? := a;
  assert n != null;
  print n != null, " ", null != n, "\n"; // None != n falls back to n.__ne__(None)
  assert D(a, 0) != D(b, 0);
  print D(a, 0) != D(b, 0), "\n";
  assert W(a) != W(b);
  print W(a) != W(b), "\n";

  var s := [a];
  assert a in s;
  assert exists x: BoxPkg.Box :: x in s;
  print exists x: BoxPkg.Box :: x in s, "\n"; // compiled with a check that x is not null
}
