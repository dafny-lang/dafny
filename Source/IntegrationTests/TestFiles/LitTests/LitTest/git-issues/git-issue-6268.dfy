// RUN: %testDafnyForEachResolver "%s"

datatype Color = Red | Blue

opaque predicate P(x: int) { x > 0 }

method M(c: Color, x: int) requires x > 0 {
  assert Before: P(x) by { reveal P(); }
  match c
  case Red =>
    assert Inside: P(x + 1) by { reveal P(); }
    reveal Before, Inside;
    assert P(x) && P(x + 1);
  case Blue =>
}

function F(c: Color, x: int): int requires x > 0 {
  match c
  case Red =>
    assert Inside: P(x) by { reveal P(); }
    reveal Inside;
    assert P(x);
    0
  case Blue => 0
}
