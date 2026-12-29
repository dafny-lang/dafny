// RUN: %exits-with 2 %baredafny generate-tests Block --solver-path doesNotExist "%s" 2> "%t"
// RUN: %exits-with 2 %baredafny find-dead-code --solver-path doesNotExist "%s" >> "%t"
// RUN: %OutputCheck --file-to-check "%t" "%s"
// CHECK-L: *** Error: No tests were generated
// CHECK: Z3 not found at
// CHECK-NOT: unreachable

module M {
  method {:testEntry} m(x: int) returns (y: int) {
    y := x;
  }
}
