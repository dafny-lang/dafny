// RUN: %testDafnyForEachResolver --expect-exit-code=2 "%s"

function F(x: int): int {
  assert A: x == x; 0
}

method M(x: int) {
  forall i | 0 <= i < x ensures true {
    assert B: i < x;
  }
  assert true by {
    assert C: x == x;
  }
  reveal A;  // error: A is not in scope here
  reveal B;  // error: B is not in scope here
  reveal C;  // error: C is not in scope here
}

method Break(x: int) {
  label B: {
    assert D: x == x;
    if x <= 0 { break B; }
    assert E: x > 0;
    if x <= 1 { break B; }
  }
  reveal D;
  reveal E;  // error: E is not in scope here
}

method NestedBreak(x: int, c: bool) {
  label B: {
    label C: {
      if c { break C; }
      assert F: x == x;
      if x <= 0 { break B; }
    }
    assert G: x > 0;
  }
  reveal G;  // error: G is not in scope here
}
