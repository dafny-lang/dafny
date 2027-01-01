// RUN: %exits-with 4 %build "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %exits-with 4 %build --solver-path=doesNotExist "%s" > "%t.nosolver"
// RUN: %OutputCheck --file-to-check "%t.nosolver" "%s"
// CHECK: Error: Fuel can only increase within a given scope.
// CHECK: Z3 not found at

// The error from the translation of module B comes before the verification error in module A,
// and before the error about the missing solver.

module A {
  lemma Wrong(x: int)
    ensures x > 0
  {
  }
}

module B {
  ghost function F(): int { 0 }

  method M() {
    assert {:fuel F,0,0} true;
  }
}
