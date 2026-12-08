// NONUNIFORM: Rust-specific regression test.
// When cargo/rustc fails to compile the generated program, its diagnostics used to be
// buffered in a status writer that was never disposed, so `dafny run` exited 3 with no
// message at all. The extern below targets a symbol that does not exist in any sidecar,
// which makes rustc fail independently of runtime trait changes.
// RUN: %exits-with 3 %baredafny run --target=rs --enforce-determinism "%s" > "%t"
// RUN: %OutputCheck --file-to-check "%t" "%s"
// CHECK: error
// CHECK: Error while compiling Rust files

method {:extern "host::definitely_missing_symbol"} Ext() returns (x: int)

method Main() {
  var v := Ext();
  print v;
}
