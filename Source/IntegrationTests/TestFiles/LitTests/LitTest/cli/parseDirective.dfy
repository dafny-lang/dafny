// [parse] shows how the command line parses, with the options' default values, instead of running it.
// RUN: %baredafny [parse] verify "%s" > "%t"
// RUN: %OutputCheck --file-to-check "%t" "%s"
// CHECK: \[ verify <.*parseDirective\.dfy> .*\*\[ --verification-time-limit <30> \]
// CHECK-NOT: Dafny program verifier
