// RUN: %testDafnyForEachCompiler "%s" -- --allow-deprecation --unicode-char false

newtype Pos = x: int | 0 < x < 100 ghost witness 1
type Yes = b: bool | b ghost witness true
datatype Pair = Pair(p: Pos, y: Yes)

method Main() {
  print Pair(2, true), "\n";
}
