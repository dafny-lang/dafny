// RUN: %tobinary %s > %t.dbin
// RUN: %exits-with 2 %resolve --enforce-determinism --input-format Binary --stdin < %t.dbin > %t
// RUN: %OutputCheck --file-to-check "%t" "%s"
// CHECK: inputFormatOpaqueBlock\.dfy\(10,2\): Error: opaque block without a body forbidden by the --enforce-determinism option
// CHECK-NOT: Error

method WithoutBody(s: set<object>)
  modifies s
{
  opaque modifies s
}

method WithEmptyBody(s: set<object>)
  modifies s
{
  opaque modifies s {}
}
