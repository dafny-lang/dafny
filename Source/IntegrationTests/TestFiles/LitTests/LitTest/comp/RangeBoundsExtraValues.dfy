// RUN: %testDafnyForEachCompiler --refresh-exit-code=0 "%s"

// In Go, the loops over these bounds also yield values outside them: values of multiplicity 0 in a multiset, and the
// upper bound of integers bounded only from above.

function F(x: int): int { x }

const ms := multiset{1, 1, 2, 3}[1 := 0]

method Main() {
  expect !(exists x | x in ms :: x < 2);
  assert F(-1) == -1;
  var neg :| neg < 0 && F(neg) == neg;
  expect neg < 0;
  print "done\n";
}
