// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %exits-with 4 %verify --unicode-char:false "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"

method FromBv16(b: bv16) returns (c: char) {
  if 0xD800 <= b < 0xE000 {
    c := b as char; // error: surrogate
  } else {
    c := b as char;
  }
}

method FromBv32(b: bv32) returns (c: char) {
  if 0xD800 <= b < 0xE000 {
    c := b as char; // error: surrogate
  } else if b < 0x11_0000 {
    c := b as char; // error with --unicode-char:false
  } else {
    c := b as char; // error: too large
  }
}

method FromOrdinal(n: nat) returns (c: char) {
  var o := n as ORDINAL;
  if 0xD800 <= n < 0xE000 {
    c := o as char; // error: surrogate
  } else if n < 0x11_0000 {
    c := o as char; // error with --unicode-char:false
  } else {
    c := o as char; // error: too large
  }
}
