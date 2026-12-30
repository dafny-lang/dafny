// No declaration or include comes from this file, so messages about the whole program are reported at its start.

// RUN: %exits-with 3 %baredafny translate cpp %args --unicode-char:true "%s" > "%t"
// RUN: %resolve --show-hints "%s" "%S/Inputs/includeCycleA.dfy" >> "%t"
// RUN: %OutputCheck --file-to-check "%t" "%s"
// CHECK-L: firstFileWithoutDeclarations.dfy(1,0): Error: Feature not supported for this compilation target: Unicode chars
// CHECK-L: firstFileWithoutDeclarations.dfy(1,0): Info: Program contains a cycle of includes, consisting of:
