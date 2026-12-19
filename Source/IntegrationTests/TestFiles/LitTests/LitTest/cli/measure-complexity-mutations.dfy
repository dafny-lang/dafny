// RUN: %exits-with 4 %baredafny measure-complexity --show-snippets false --use-basename-for-filename --mutations 10 --resource-limit 300e3 "%s" > %t
// RUN: %exits-with 4 %baredafny measure-complexity --show-snippets false --use-basename-for-filename --mutations 10 --worst-amount 2 --isolate-assertions --max-resource-deviation 20 "%s" >> %t
// RUN: %exits-with 1 %baredafny measure-complexity --show-snippets false --use-basename-for-filename --max-resource-deviation 20 "%s" >> %t
// RUN: %OutputCheck --file-to-check "%t" "%s"
// CHECK: 1 of 2 assertion batches verified with some of the 10 mutations but not with others
// CHECK: measure-complexity-mutations.dfy\(\d+,\d+\): M \(correctness\) failed with 7 of 10 mutations
// CHECK: 0 of 6 assertion batches verified with some of the 10 mutations but not with others
// CHECK: The 2 assertion batches with the highest relative standard deviation of their resource count:
// CHECK: measure-complexity-mutations.dfy\(\d+,\d+\): M \(correctness\) \(assertion batch 4\): mean \d+, relative standard deviation \d+\.\d%
// CHECK: measure-complexity-mutations.dfy\(\d+,\d+\): .*: mean \d+, relative standard deviation 0\.0%
// CHECK-NEXT: measure-complexity-mutations.dfy\(\d+,\d+\): Error: the resource count of M \(correctness\) \(assertion batch 4\) varies too much between mutations: its relative standard deviation is \d+\.\d%, above the limit of 20% set by --max-resource-deviation
// CHECK-NOT: varies too much
// CHECK: --max-resource-deviation requires --mutations to be at least 2

newtype uint32 = x: int | 0 <= x < 0x1_0000_0000

method M(x: uint32) {
  assert (x as bv32) as uint32 <= x;
}
