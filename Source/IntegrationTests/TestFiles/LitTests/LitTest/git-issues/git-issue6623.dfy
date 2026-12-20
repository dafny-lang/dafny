// NONUNIFORM: Rust-specific regression for string literal translation.
// RUN: %baredafny run --target=rs --enforce-determinism "%s"

method Main() {
  expect "\U{1F600}" == [0x1F600 as char];
  expect "A\U{0_0042}\n\U{0}" == ['A', 'B', '\n', 0 as char];
  expect "\\U{1F600}" == @"\U{1F600}";
  expect @"\U{1F600}" == "\\" + "U{1F600}";
  expect "\\\U{1_F600}" == ['\\', 0x1F600 as char];
}
