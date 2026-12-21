// RUN: %testDafnyForEachCompiler "%s"

newtype u8 = x | 0 <= x < 256
newtype u16 = x | 0 <= x < 65536

method Main() {
  var m: u16 := 40000;
  var a := new bool[m, 2];
  var n: u8 := 200;
  var b := new int[n](i => i);
  print a.Length0, " ", a.Length1, " ", b[199], "\n";
}
