// NONUNIFORM: Only C# for now
// RUN: %run "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

type NonZero32 = x: fp32 | !x.IsZero witness 1.0
type NonZero64 = x: fp64 | !x.IsZero witness 1.0

class Cell<T(0)> {
  var x: T
}

method Main() {
  var a := new NonZero32[1];
  var b := new NonZero64[1];
  print a[0].IsZero, " ", b[0].IsZero, "\n";
  var c := new fp32[1];
  var d := new Cell<fp32>;
  var e := new Cell<fp64>;
  print c[0].IsZero, " ", d.x.IsZero, " ", e.x.IsZero, "\n";
}
