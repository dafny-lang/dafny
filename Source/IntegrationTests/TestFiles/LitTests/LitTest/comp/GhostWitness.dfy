// RUN: %testDafnyForEachCompiler "%s"

newtype R = r: real | 0.0 < r ghost witness 1.0
type Yes = b: bool | b ghost witness true

method Main() {
  var r: R := 2.5;
  var y: Yes := true;
  print r, " ", y, "\n";
}
