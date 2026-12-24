// NONUNIFORM: fp32 is only supported by the C# backend
// RUN: %run "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

method Main() {
  var a := new fp32[2];
  print a[0], "\n";
}
