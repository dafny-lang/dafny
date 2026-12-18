// NONUNIFORM: Rust-specific regression for Dafny issue #5996.
// RUN: %baredafny run --target=rs --enforce-determinism "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

newtype uint8 = x: nat | 0 <= x < 256

method Main() {
  // Zero-arity function: exercises the missing/incorrect function runtime trait case.
  var zero := () => 1;

  // Nonzero arity and a newtype argument: preserves the issue's second example.
  var identity := (n: uint8) => n;

  // Captured local and repeated calls: exercises closure capture and reuse.
  var offset := 10;
  var addOffset := (n: int) => n + offset;

  print zero, "\n";
  print identity, "\n";
  print zero(), "\n";
  print identity(7 as uint8), "\n";
  print addOffset(5), "\n";
  print addOffset(7), "\n";

  expect zero() == 1;
  expect identity(7 as uint8) == 7 as uint8;
  expect addOffset(5) == 15;
  expect addOffset(7) == 17;
}
