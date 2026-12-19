// NONUNIFORM: Rust-specific regression for Dafny issue #6590 (width and operator matrix).
// RUN: %baredafny run --target=rs --enforce-determinism "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// For every width whose logical size is smaller than its native representation
// (bv7 in u8, bv33 in u64, ...), arithmetic results must be truncated back to
// the logical width: every operation below is modulo 2^Width. Widths that are
// exactly native (bv8, bv16, bv32, bv64, bv128) must keep using plain wrapping
// arithmetic with no mask. Each value is checked by the verifier and again at
// runtime by printing it (compared by the .expect file).
method Main() {
  // Width 1: max = 1, high bit = 1
  var z1, o1: bv1 := 0, 1;
  expect z1 - o1 == 0x0001;
  expect o1 - o1 == 0x0000;
  expect z1 + o1 == 0x0001;
  expect o1 + o1 == 0x0000;
  expect o1 * o1 == 0x0001;
  expect -o1 == 0x0001;
  expect !z1 == 0x0001;
  expect !o1 == 0x0000;
  print "bv1:", " ", z1 - o1, " ", o1 - o1, " ", z1 + o1, " ", o1 + o1, " ", o1 * o1, " ", -o1, " ", !z1, " ", !o1, "\n";
  // Width 7: max = 127, high bit = 64
  var z7: bv7 := 0;
  var o7: bv7 := 1;
  var m7: bv7 := 0x007F;
  var h7: bv7 := 0x0040;
  var s7: bv7 := 6;  // shift amount, also of type bv7
  var c7: bv7 := 3;
  expect z7 - o7 == 0x007F;
  expect o7 - o7 == 0x0000;
  expect z7 + o7 == 0x0001;
  expect m7 + 1 == 0x0000;
  expect m7 + o7 == 0x0000;
  expect m7 * 2 == 0x007E;
  expect h7 * 2 == 0x0000;
  expect h7 + h7 == 0x0000;
  expect m7 * 2 + o7 == 0x007F;
  expect m7 * o7 - o7 - o7 == 0x007D;
  expect -o7 == 0x007F;
  expect -m7 == 0x0001;
  expect !z7 == 0x007F;
  expect !m7 == 0x0000;
  expect !h7 == 0x003F;
  expect c7 << s7 == 0x0040;
  expect (h7 << 1) >> 1 == 0x0000;
  print "bv7:", " ", z7 - o7, " ", o7 - o7, " ", z7 + o7, " ", m7 + 1, " ", m7 + o7, " ", m7 * 2, " ", h7 * 2, " ", h7 + h7, " ", m7 * 2 + o7, " ", m7 * o7 - o7 - o7, " ", -o7, " ", -m7, " ", !z7, " ", !m7, " ", !h7, " ", c7 << s7, " ", (h7 << 1) >> 1, "\n";
  // Width 8: max = 255, high bit = 128
  var z8: bv8 := 0;
  var o8: bv8 := 1;
  var m8: bv8 := 0x00FF;
  var h8: bv8 := 0x0080;
  var s8: bv8 := 7;  // shift amount, also of type bv8
  var c8: bv8 := 3;
  expect z8 - o8 == 0x00FF;
  expect o8 - o8 == 0x0000;
  expect z8 + o8 == 0x0001;
  expect m8 + 1 == 0x0000;
  expect m8 + o8 == 0x0000;
  expect m8 * 2 == 0x00FE;
  expect h8 * 2 == 0x0000;
  expect h8 + h8 == 0x0000;
  expect m8 * 2 + o8 == 0x00FF;
  expect m8 * o8 - o8 - o8 == 0x00FD;
  expect -o8 == 0x00FF;
  expect -m8 == 0x0001;
  expect !z8 == 0x00FF;
  expect !m8 == 0x0000;
  expect !h8 == 0x007F;
  expect c8 << s8 == 0x0080;
  expect (h8 << 1) >> 1 == 0x0000;
  print "bv8:", " ", z8 - o8, " ", o8 - o8, " ", z8 + o8, " ", m8 + 1, " ", m8 + o8, " ", m8 * 2, " ", h8 * 2, " ", h8 + h8, " ", m8 * 2 + o8, " ", m8 * o8 - o8 - o8, " ", -o8, " ", -m8, " ", !z8, " ", !m8, " ", !h8, " ", c8 << s8, " ", (h8 << 1) >> 1, "\n";
  // Width 9: max = 511, high bit = 256
  var z9: bv9 := 0;
  var o9: bv9 := 1;
  var m9: bv9 := 0x01FF;
  var h9: bv9 := 0x0100;
  var s9: bv9 := 8;  // shift amount, also of type bv9
  var c9: bv9 := 3;
  expect z9 - o9 == 0x01FF;
  expect o9 - o9 == 0x0000;
  expect z9 + o9 == 0x0001;
  expect m9 + 1 == 0x0000;
  expect m9 + o9 == 0x0000;
  expect m9 * 2 == 0x01FE;
  expect h9 * 2 == 0x0000;
  expect h9 + h9 == 0x0000;
  expect m9 * 2 + o9 == 0x01FF;
  expect m9 * o9 - o9 - o9 == 0x01FD;
  expect -o9 == 0x01FF;
  expect -m9 == 0x0001;
  expect !z9 == 0x01FF;
  expect !m9 == 0x0000;
  expect !h9 == 0x00FF;
  expect c9 << s9 == 0x0100;
  expect (h9 << 1) >> 1 == 0x0000;
  print "bv9:", " ", z9 - o9, " ", o9 - o9, " ", z9 + o9, " ", m9 + 1, " ", m9 + o9, " ", m9 * 2, " ", h9 * 2, " ", h9 + h9, " ", m9 * 2 + o9, " ", m9 * o9 - o9 - o9, " ", -o9, " ", -m9, " ", !z9, " ", !m9, " ", !h9, " ", c9 << s9, " ", (h9 << 1) >> 1, "\n";
  // Width 16: max = 65535, high bit = 32768
  var z16: bv16 := 0;
  var o16: bv16 := 1;
  var m16: bv16 := 0xFFFF;
  var h16: bv16 := 0x8000;
  var s16: bv16 := 15;  // shift amount, also of type bv16
  var c16: bv16 := 3;
  expect z16 - o16 == 0xFFFF;
  expect o16 - o16 == 0x0000;
  expect z16 + o16 == 0x0001;
  expect m16 + 1 == 0x0000;
  expect m16 + o16 == 0x0000;
  expect m16 * 2 == 0xFFFE;
  expect h16 * 2 == 0x0000;
  expect h16 + h16 == 0x0000;
  expect m16 * 2 + o16 == 0xFFFF;
  expect m16 * o16 - o16 - o16 == 0xFFFD;
  expect -o16 == 0xFFFF;
  expect -m16 == 0x0001;
  expect !z16 == 0xFFFF;
  expect !m16 == 0x0000;
  expect !h16 == 0x7FFF;
  expect c16 << s16 == 0x8000;
  expect (h16 << 1) >> 1 == 0x0000;
  print "bv16:", " ", z16 - o16, " ", o16 - o16, " ", z16 + o16, " ", m16 + 1, " ", m16 + o16, " ", m16 * 2, " ", h16 * 2, " ", h16 + h16, " ", m16 * 2 + o16, " ", m16 * o16 - o16 - o16, " ", -o16, " ", -m16, " ", !z16, " ", !m16, " ", !h16, " ", c16 << s16, " ", (h16 << 1) >> 1, "\n";
  // Width 17: max = 131071, high bit = 65536
  var z17: bv17 := 0;
  var o17: bv17 := 1;
  var m17: bv17 := 0x0001_FFFF;
  var h17: bv17 := 0x0001_0000;
  var s17: bv17 := 16;  // shift amount, also of type bv17
  var c17: bv17 := 3;
  expect z17 - o17 == 0x0001_FFFF;
  expect o17 - o17 == 0x0000;
  expect z17 + o17 == 0x0001;
  expect m17 + 1 == 0x0000;
  expect m17 + o17 == 0x0000;
  expect m17 * 2 == 0x0001_FFFE;
  expect h17 * 2 == 0x0000;
  expect h17 + h17 == 0x0000;
  expect m17 * 2 + o17 == 0x0001_FFFF;
  expect m17 * o17 - o17 - o17 == 0x0001_FFFD;
  expect -o17 == 0x0001_FFFF;
  expect -m17 == 0x0001;
  expect !z17 == 0x0001_FFFF;
  expect !m17 == 0x0000;
  expect !h17 == 0xFFFF;
  expect c17 << s17 == 0x0001_0000;
  expect (h17 << 1) >> 1 == 0x0000;
  print "bv17:", " ", z17 - o17, " ", o17 - o17, " ", z17 + o17, " ", m17 + 1, " ", m17 + o17, " ", m17 * 2, " ", h17 * 2, " ", h17 + h17, " ", m17 * 2 + o17, " ", m17 * o17 - o17 - o17, " ", -o17, " ", -m17, " ", !z17, " ", !m17, " ", !h17, " ", c17 << s17, " ", (h17 << 1) >> 1, "\n";
  // Width 32: max = 4294967295, high bit = 2147483648
  var z32: bv32 := 0;
  var o32: bv32 := 1;
  var m32: bv32 := 0xFFFF_FFFF;
  var h32: bv32 := 0x8000_0000;
  var s32: bv32 := 31;  // shift amount, also of type bv32
  var c32: bv32 := 3;
  expect z32 - o32 == 0xFFFF_FFFF;
  expect o32 - o32 == 0x0000;
  expect z32 + o32 == 0x0001;
  expect m32 + 1 == 0x0000;
  expect m32 + o32 == 0x0000;
  expect m32 * 2 == 0xFFFF_FFFE;
  expect h32 * 2 == 0x0000;
  expect h32 + h32 == 0x0000;
  expect m32 * 2 + o32 == 0xFFFF_FFFF;
  expect m32 * o32 - o32 - o32 == 0xFFFF_FFFD;
  expect -o32 == 0xFFFF_FFFF;
  expect -m32 == 0x0001;
  expect !z32 == 0xFFFF_FFFF;
  expect !m32 == 0x0000;
  expect !h32 == 0x7FFF_FFFF;
  expect c32 << s32 == 0x8000_0000;
  expect (h32 << 1) >> 1 == 0x0000;
  print "bv32:", " ", z32 - o32, " ", o32 - o32, " ", z32 + o32, " ", m32 + 1, " ", m32 + o32, " ", m32 * 2, " ", h32 * 2, " ", h32 + h32, " ", m32 * 2 + o32, " ", m32 * o32 - o32 - o32, " ", -o32, " ", -m32, " ", !z32, " ", !m32, " ", !h32, " ", c32 << s32, " ", (h32 << 1) >> 1, "\n";
  // Width 33: max = 8589934591, high bit = 4294967296
  var z33: bv33 := 0;
  var o33: bv33 := 1;
  var m33: bv33 := 0x0001_FFFF_FFFF;
  var h33: bv33 := 0x0001_0000_0000;
  var s33: bv33 := 32;  // shift amount, also of type bv33
  var c33: bv33 := 3;
  expect z33 - o33 == 0x0001_FFFF_FFFF;
  expect o33 - o33 == 0x0000;
  expect z33 + o33 == 0x0001;
  expect m33 + 1 == 0x0000;
  expect m33 + o33 == 0x0000;
  expect m33 * 2 == 0x0001_FFFF_FFFE;
  expect h33 * 2 == 0x0000;
  expect h33 + h33 == 0x0000;
  expect m33 * 2 + o33 == 0x0001_FFFF_FFFF;
  expect m33 * o33 - o33 - o33 == 0x0001_FFFF_FFFD;
  expect -o33 == 0x0001_FFFF_FFFF;
  expect -m33 == 0x0001;
  expect !z33 == 0x0001_FFFF_FFFF;
  expect !m33 == 0x0000;
  expect !h33 == 0xFFFF_FFFF;
  expect c33 << s33 == 0x0001_0000_0000;
  expect (h33 << 1) >> 1 == 0x0000;
  print "bv33:", " ", z33 - o33, " ", o33 - o33, " ", z33 + o33, " ", m33 + 1, " ", m33 + o33, " ", m33 * 2, " ", h33 * 2, " ", h33 + h33, " ", m33 * 2 + o33, " ", m33 * o33 - o33 - o33, " ", -o33, " ", -m33, " ", !z33, " ", !m33, " ", !h33, " ", c33 << s33, " ", (h33 << 1) >> 1, "\n";
  // Width 53: max = 9007199254740991, high bit = 4503599627370496
  var z53: bv53 := 0;
  var o53: bv53 := 1;
  var m53: bv53 := 0x001F_FFFF_FFFF_FFFF;
  var h53: bv53 := 0x0010_0000_0000_0000;
  var s53: bv53 := 52;  // shift amount, also of type bv53
  var c53: bv53 := 3;
  expect z53 - o53 == 0x001F_FFFF_FFFF_FFFF;
  expect o53 - o53 == 0x0000;
  expect z53 + o53 == 0x0001;
  expect m53 + 1 == 0x0000;
  expect m53 + o53 == 0x0000;
  expect m53 * 2 == 0x001F_FFFF_FFFF_FFFE;
  expect h53 * 2 == 0x0000;
  expect h53 + h53 == 0x0000;
  expect m53 * 2 + o53 == 0x001F_FFFF_FFFF_FFFF;
  expect m53 * o53 - o53 - o53 == 0x001F_FFFF_FFFF_FFFD;
  expect -o53 == 0x001F_FFFF_FFFF_FFFF;
  expect -m53 == 0x0001;
  expect !z53 == 0x001F_FFFF_FFFF_FFFF;
  expect !m53 == 0x0000;
  expect !h53 == 0x000F_FFFF_FFFF_FFFF;
  expect c53 << s53 == 0x0010_0000_0000_0000;
  expect (h53 << 1) >> 1 == 0x0000;
  print "bv53:", " ", z53 - o53, " ", o53 - o53, " ", z53 + o53, " ", m53 + 1, " ", m53 + o53, " ", m53 * 2, " ", h53 * 2, " ", h53 + h53, " ", m53 * 2 + o53, " ", m53 * o53 - o53 - o53, " ", -o53, " ", -m53, " ", !z53, " ", !m53, " ", !h53, " ", c53 << s53, " ", (h53 << 1) >> 1, "\n";
  // Width 63: max = 9223372036854775807, high bit = 4611686018427387904
  var z63: bv63 := 0;
  var o63: bv63 := 1;
  var m63: bv63 := 0x7FFF_FFFF_FFFF_FFFF;
  var h63: bv63 := 0x4000_0000_0000_0000;
  var s63: bv63 := 62;  // shift amount, also of type bv63
  var c63: bv63 := 3;
  expect z63 - o63 == 0x7FFF_FFFF_FFFF_FFFF;
  expect o63 - o63 == 0x0000;
  expect z63 + o63 == 0x0001;
  expect m63 + 1 == 0x0000;
  expect m63 + o63 == 0x0000;
  expect m63 * 2 == 0x7FFF_FFFF_FFFF_FFFE;
  expect h63 * 2 == 0x0000;
  expect h63 + h63 == 0x0000;
  expect m63 * 2 + o63 == 0x7FFF_FFFF_FFFF_FFFF;
  expect m63 * o63 - o63 - o63 == 0x7FFF_FFFF_FFFF_FFFD;
  expect -o63 == 0x7FFF_FFFF_FFFF_FFFF;
  expect -m63 == 0x0001;
  expect !z63 == 0x7FFF_FFFF_FFFF_FFFF;
  expect !m63 == 0x0000;
  expect !h63 == 0x3FFF_FFFF_FFFF_FFFF;
  expect c63 << s63 == 0x4000_0000_0000_0000;
  expect (h63 << 1) >> 1 == 0x0000;
  print "bv63:", " ", z63 - o63, " ", o63 - o63, " ", z63 + o63, " ", m63 + 1, " ", m63 + o63, " ", m63 * 2, " ", h63 * 2, " ", h63 + h63, " ", m63 * 2 + o63, " ", m63 * o63 - o63 - o63, " ", -o63, " ", -m63, " ", !z63, " ", !m63, " ", !h63, " ", c63 << s63, " ", (h63 << 1) >> 1, "\n";
  // Width 64: max = 18446744073709551615, high bit = 9223372036854775808
  var z64: bv64 := 0;
  var o64: bv64 := 1;
  var m64: bv64 := 0xFFFF_FFFF_FFFF_FFFF;
  var h64: bv64 := 0x8000_0000_0000_0000;
  var s64: bv64 := 63;  // shift amount, also of type bv64
  var c64: bv64 := 3;
  expect z64 - o64 == 0xFFFF_FFFF_FFFF_FFFF;
  expect o64 - o64 == 0x0000;
  expect z64 + o64 == 0x0001;
  expect m64 + 1 == 0x0000;
  expect m64 + o64 == 0x0000;
  expect m64 * 2 == 0xFFFF_FFFF_FFFF_FFFE;
  expect h64 * 2 == 0x0000;
  expect h64 + h64 == 0x0000;
  expect m64 * 2 + o64 == 0xFFFF_FFFF_FFFF_FFFF;
  expect m64 * o64 - o64 - o64 == 0xFFFF_FFFF_FFFF_FFFD;
  expect -o64 == 0xFFFF_FFFF_FFFF_FFFF;
  expect -m64 == 0x0001;
  expect !z64 == 0xFFFF_FFFF_FFFF_FFFF;
  expect !m64 == 0x0000;
  expect !h64 == 0x7FFF_FFFF_FFFF_FFFF;
  expect c64 << s64 == 0x8000_0000_0000_0000;
  expect (h64 << 1) >> 1 == 0x0000;
  print "bv64:", " ", z64 - o64, " ", o64 - o64, " ", z64 + o64, " ", m64 + 1, " ", m64 + o64, " ", m64 * 2, " ", h64 * 2, " ", h64 + h64, " ", m64 * 2 + o64, " ", m64 * o64 - o64 - o64, " ", -o64, " ", -m64, " ", !z64, " ", !m64, " ", !h64, " ", c64 << s64, " ", (h64 << 1) >> 1, "\n";
  // Width 65: max = 36893488147419103231, high bit = 18446744073709551616
  var z65: bv65 := 0;
  var o65: bv65 := 1;
  var m65: bv65 := 0x0001_FFFF_FFFF_FFFF_FFFF;
  var h65: bv65 := 0x0001_0000_0000_0000_0000;
  var s65: bv65 := 64;  // shift amount, also of type bv65
  var c65: bv65 := 3;
  expect z65 - o65 == 0x0001_FFFF_FFFF_FFFF_FFFF;
  expect o65 - o65 == 0x0000;
  expect z65 + o65 == 0x0001;
  expect m65 + 1 == 0x0000;
  expect m65 + o65 == 0x0000;
  expect m65 * 2 == 0x0001_FFFF_FFFF_FFFF_FFFE;
  expect h65 * 2 == 0x0000;
  expect h65 + h65 == 0x0000;
  expect m65 * 2 + o65 == 0x0001_FFFF_FFFF_FFFF_FFFF;
  expect m65 * o65 - o65 - o65 == 0x0001_FFFF_FFFF_FFFF_FFFD;
  expect -o65 == 0x0001_FFFF_FFFF_FFFF_FFFF;
  expect -m65 == 0x0001;
  expect !z65 == 0x0001_FFFF_FFFF_FFFF_FFFF;
  expect !m65 == 0x0000;
  expect !h65 == 0xFFFF_FFFF_FFFF_FFFF;
  expect c65 << s65 == 0x0001_0000_0000_0000_0000;
  expect (h65 << 1) >> 1 == 0x0000;
  print "bv65:", " ", z65 - o65, " ", o65 - o65, " ", z65 + o65, " ", m65 + 1, " ", m65 + o65, " ", m65 * 2, " ", h65 * 2, " ", h65 + h65, " ", m65 * 2 + o65, " ", m65 * o65 - o65 - o65, " ", -o65, " ", -m65, " ", !z65, " ", !m65, " ", !h65, " ", c65 << s65, " ", (h65 << 1) >> 1, "\n";
  // Width 127: max = 170141183460469231731687303715884105727, high bit = 85070591730234615865843651857942052864
  var z127: bv127 := 0;
  var o127: bv127 := 1;
  var m127: bv127 := 0x7FFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF;
  var h127: bv127 := 0x4000_0000_0000_0000_0000_0000_0000_0000;
  var s127: bv127 := 126;  // shift amount, also of type bv127
  var c127: bv127 := 3;
  expect z127 - o127 == 0x7FFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF;
  expect o127 - o127 == 0x0000;
  expect z127 + o127 == 0x0001;
  expect m127 + 1 == 0x0000;
  expect m127 + o127 == 0x0000;
  expect m127 * 2 == 0x7FFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFE;
  expect h127 * 2 == 0x0000;
  expect h127 + h127 == 0x0000;
  expect m127 * 2 + o127 == 0x7FFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF;
  expect m127 * o127 - o127 - o127 == 0x7FFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFD;
  expect -o127 == 0x7FFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF;
  expect -m127 == 0x0001;
  expect !z127 == 0x7FFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF;
  expect !m127 == 0x0000;
  expect !h127 == 0x3FFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF;
  expect c127 << s127 == 0x4000_0000_0000_0000_0000_0000_0000_0000;
  expect (h127 << 1) >> 1 == 0x0000;
  print "bv127:", " ", z127 - o127, " ", o127 - o127, " ", z127 + o127, " ", m127 + 1, " ", m127 + o127, " ", m127 * 2, " ", h127 * 2, " ", h127 + h127, " ", m127 * 2 + o127, " ", m127 * o127 - o127 - o127, " ", -o127, " ", -m127, " ", !z127, " ", !m127, " ", !h127, " ", c127 << s127, " ", (h127 << 1) >> 1, "\n";
  // Width 128: max = 340282366920938463463374607431768211455, high bit = 170141183460469231731687303715884105728
  var z128: bv128 := 0;
  var o128: bv128 := 1;
  var m128: bv128 := 0xFFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF;
  var h128: bv128 := 0x8000_0000_0000_0000_0000_0000_0000_0000;
  var s128: bv128 := 127;  // shift amount, also of type bv128
  var c128: bv128 := 3;
  expect z128 - o128 == 0xFFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF;
  expect o128 - o128 == 0x0000;
  expect z128 + o128 == 0x0001;
  expect m128 + 1 == 0x0000;
  expect m128 + o128 == 0x0000;
  expect m128 * 2 == 0xFFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFE;
  expect h128 * 2 == 0x0000;
  expect h128 + h128 == 0x0000;
  expect m128 * 2 + o128 == 0xFFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF;
  expect m128 * o128 - o128 - o128 == 0xFFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFD;
  expect -o128 == 0xFFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF;
  expect -m128 == 0x0001;
  expect !z128 == 0xFFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF;
  expect !m128 == 0x0000;
  expect !h128 == 0x7FFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF;
  expect c128 << s128 == 0x8000_0000_0000_0000_0000_0000_0000_0000;
  expect (h128 << 1) >> 1 == 0x0000;
  print "bv128:", " ", z128 - o128, " ", o128 - o128, " ", z128 + o128, " ", m128 + 1, " ", m128 + o128, " ", m128 * 2, " ", h128 * 2, " ", h128 + h128, " ", m128 * 2 + o128, " ", m128 * o128 - o128 - o128, " ", -o128, " ", -m128, " ", !z128, " ", !m128, " ", !h128, " ", c128 << s128, " ", (h128 << 1) >> 1, "\n";
}
