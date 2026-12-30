// RUN: %testDafnyForEachResolver --expect-exit-code=2 "%s" -- --referrers

class Test {
  var x: int
}

method M(t: Test) {
  ghost var a := ~t`x;  // error: not a numeric literal
}
