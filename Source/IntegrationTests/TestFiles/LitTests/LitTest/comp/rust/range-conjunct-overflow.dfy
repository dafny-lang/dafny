// NONUNIFORM: Rust traps on overflow
// RUN: %baredafny run --target=rs --enforce-determinism "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

newtype u8 = x: int | 0 <= x < 0x100
newtype i8 = x: int | -0x80 <= x < 0x80

predicate Fits(i: u8, j: u8) { i < 255 }

predicate Above(i: i8, j: i8) { i > -0x80 }

method Main() {
  // i + 1 overflows u8 where Fits(i, j) does not hold, and i / -1 overflows i8 where Above(i, j) does not, so both wait.
  var fits := set i: u8, j: u8 | j < 3 && Fits(i, j) && i + 1 > 0 :: i;
  var negated := set i: i8, j: i8 | j < 3 && Above(i, j) && i / -1 > 0 :: i;
  print |fits|, " ", |negated|, " ", forall i: u8, j: u8 | j < 3 && Fits(i, j) && i + 1 > 0 :: i < 255, "\n";
}
