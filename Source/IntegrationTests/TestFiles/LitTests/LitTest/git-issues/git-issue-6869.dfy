// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

newtype uint8 = x: int | 0 <= x < 256
newtype Bag = m: multiset<int> | true

method OutOfRange(m: Bag) requires m[3] == 300 {
  var u: uint8 := m[3]; // error: 300 is not a uint8
}

method InRange(m: Bag) requires m[3] < 256 {
  var u: uint8 := m[3];
}
