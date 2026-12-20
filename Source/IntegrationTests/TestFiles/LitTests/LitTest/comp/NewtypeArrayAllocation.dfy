// NONUNIFORM: Java-only regression test for unsigned newtype array sizes (#6610)
// RUN: %run --no-verify --target:java "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

newtype u8 = x | 0 <= x < 256
newtype u16 = x | 0 <= x < 65536

method Main() {
  var n: u8 := 200;
  var a := new int[n];
  var m: u16 := 40000;
  var b := new bool[m, 2];
  var c := new int[n](i => i);
  print a.Length, " ", b.Length0, " ", b.Length1, " ", c[199], "\n";
}
