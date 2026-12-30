// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"

iterator Evens() yields (n: nat) {
  for i := 0 to * decreases i % 2 { if i % 2 == 0 { yield i; } }
}

iterator Nested() yields (n: nat) {
  for i := 0 to * { yield i; for j := 0 to i { if j == 3 { yield j; } } } // the inner loop need not yield
}

iterator NoDecreases() yields (n: nat) {
  for i := 0 to * { if i % 2 == 0 { yield i; } } // error: not every iteration yields
}

iterator WrongDecreases() yields (n: nat) {
  for i := 0 to * decreases 0 { if i % 2 == 0 { yield i; } } // error: not every iteration yields, and 0 does not decrease
}
