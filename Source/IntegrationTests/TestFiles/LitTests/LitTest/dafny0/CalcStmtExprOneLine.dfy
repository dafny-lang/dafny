// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

method M(x: int) {
  assert (calc < { x; x + 1; } x < x + 1);
  assert (calc < { x; } false); // error: a one-line calc proves nothing
}
