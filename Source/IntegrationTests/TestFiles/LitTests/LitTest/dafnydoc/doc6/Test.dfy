// RUN: %baredafny doc --output "%t" "%s"
// RUN: %OutputCheck --file-to-check "%t/B_66.html" "%s"
// CHECK: module B refines

module A {}

module B refines A {
  export
}
