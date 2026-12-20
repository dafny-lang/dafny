// NONUNIFORM: Rust-specific regression test.
// RUN: %exits-with 3 %baredafny run --target=rs --enforce-determinism "%s" > "%t"
// RUN: %OutputCheck --file-to-check "%t" "%s"
// CHECK: error\[E[0-9]+\]
// CHECK: Error while compiling Rust files

method {:extern} Ext()

method Main() {
  Ext();
}
