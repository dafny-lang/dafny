// RUN: %baredafny verify --help-internal > "%t"
// Help for a hidden command shows its hidden options too:
// RUN: %baredafny extract --help >> "%t"
// RUN: %OutputCheck --file-to-check "%t" "%s"
// CHECK: --rprint <file>
// CHECK: extract <module> <output> \[<file>\.\.\.\] \[options\]
// CHECK: --rprint <file>
