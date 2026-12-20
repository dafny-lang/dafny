// NONUNIFORM: Rust-specific regression for Dafny issue #6590.
// RUN: %baredafny run --target=rs --enforce-determinism "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

type B7 = bv7
type S7 = i: bv7 | i < 100

method Main() {
  var x: bv7 := 0;
  var y := x - 1;
  assert y == 127;

  var max7: bv7 := 127;
  var plus7 := max7 + 1;
  var times7 := max7 * 2;
  assert plus7 == 0 && times7 == 126;

  var o: bv7 := 5;
  var z33: bv33 := 0;
  var m53: bv53 := 0x1F_FFFF_FFFF_FFFF;
  var b, c, f, k := -o, !o, z33 - 1, m53 + 2;
  assert b == 123 && c == 122 && f == 0x1_FFFF_FFFF && k == 1;

  assert o << 5 == 32;

  var b7: B7 := 5;
  assert b7 * 26 == 2 && b7 << 5 == 32;

  var w: S7 := 5;
  assert w * 26 == 2 && w << 5 == 32;

  var xc: bv7, yc: bv7, bc := 0, 5, true;

  print y, " ", y == 127, " ", plus7, " ", times7, " ", b, " ", c, " ", f, " ", k, "\n";
  var table := new int[128](i => i);
  print table[y as int], "\n";
  print o << 5, " ", b7 * 26, " ", b7 << 5, " ", w * 26, " ", w << 5, "\n";
  print (xc - 1 < yc) == bc, "\n";
}
