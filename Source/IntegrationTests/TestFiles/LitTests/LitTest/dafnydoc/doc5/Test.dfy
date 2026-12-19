// RUN: %baredafny doc --file-name "relative=%S/.." --output "%t" "%s"
// RUN: %OutputCheck --file-to-check "%t/Test_13716.html" "%s"
// CHECK: From file: doc5[/\\]Test.dfy

module Test {}
