// RUN: %testDafnyForEachCompiler "%s" -- --allow-deprecation --unicode-char false

newtype int32 = x: int | -0x8000_0000 <= x < 0x8000_0000
type S = x: int32 | x >= 0 witness 5
type T = s: S | s != 5

class C {
  var t: T
  constructor () {}
}

method Main() {
  var c := new C();
  print c.t, "\n";
}
