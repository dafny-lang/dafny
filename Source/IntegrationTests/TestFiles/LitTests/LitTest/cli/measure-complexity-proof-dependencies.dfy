// RUN: %baredafny measure-complexity --show-snippets false --use-basename-for-filename --mutations 3 --analyze-proofs --allow-warnings --verification-coverage-report "%t.coverage" "%s" > %t
// RUN: %OutputCheck --file-to-check "%t" "%s"
// Each mutation reports the warning about Vacuous once, and nothing about NotVacuous.
// The coverage report needs the proof dependency IDs of all three mutations.
// CHECK: Starting verification of mutation 1/3
// CHECK-NEXT: measure-complexity-proof-dependencies.dfy\(\d+,\d+\): Warning: ensures clause proved using contradictory assumptions
// CHECK-NEXT: Starting verification of mutation 2/3
// CHECK-NEXT: measure-complexity-proof-dependencies.dfy\(\d+,\d+\): Warning: ensures clause proved using contradictory assumptions
// CHECK-NEXT: Starting verification of mutation 3/3
// CHECK-NEXT: measure-complexity-proof-dependencies.dfy\(\d+,\d+\): Warning: ensures clause proved using contradictory assumptions
// CHECK-NEXT: The total consumed resources are \d+

method Vacuous(x: int)
  requires x > 0 && x < 0
  ensures x == 5
{
}

method NotVacuous(y: int) returns (r: int)
  ensures r == y + 1
{
  r := y + 1;
}
