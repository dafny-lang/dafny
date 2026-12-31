// NONUNIFORM: JavaScript-specific regression test
// RUN: %run --target js "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

method Main() {
  var a := seq(200000, i => i);
  var b := a + [7];
  print |b|, " ", b[200000], "\n";
  var c := [7] + a;
  print |c|, " ", c[200000], "\n";

  var arr := new int[200000](i => i);
  var all := arr[..];
  var tail := arr[1..];
  var front := arr[..199999];
  print |all|, " ", |tail|, " ", |front|, "\n";

  // Quantifying over a sequence goes through its unique elements
  var zeros := seq(200000, i => 0);
  print forall x <- zeros :: x == 0, "\n";
}
