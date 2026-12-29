// RUN: %testDafnyForEachCompiler "%s" -- --allow-deprecation --unicode-char false

newtype Pos = x: int | 0 < x < 100 ghost witness 1

method Main() {
  var p: Pos := 2;
  print p, "\n";
}
