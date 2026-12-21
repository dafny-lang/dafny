// RUN: %verify --reads-clauses-on-methods --isolate-assertions --log-format:text "%s" > "%t"
// RUN: %OutputCheck --file-to-check "%t" "%s"
// CHECK: all array indices are in the domain of the initialization function
// CHECK-NOT: reads clause
// CHECK: all sequence indices are in the domain of the initialization function
// CHECK-NOT: reads clause

// The type of both initialization functions, nat -> int, rules out reads, so applying them is not reads-checked.
method TotalInitializers(n: nat)
  reads {}
{
  var a := new int[n](i => 0);
  var s := seq(n, i => 0);
}
