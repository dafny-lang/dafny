// The snippet of an error located in the standard library shows the library's Dafny code.
// RUN: %exits-with 2 %resolve --standard-libraries:true --show-snippets:true "%s" > "%t"
// RUN: %OutputCheck --file-to-check "%t" "%s"
// CHECK: DafnyStandardLibraries.dfy\(\d+,\d+\): Error: Duplicate module name: Wrappers
// CHECK-NEXT: ^ +\|$
// CHECK-NEXT: ^\d+ \| module Std.Wrappers \{$
module Std.Wrappers {
}
