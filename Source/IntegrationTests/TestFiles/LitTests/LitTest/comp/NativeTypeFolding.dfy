// RUN: %testDafnyForEachCompiler --refresh-exit-code=0 "%s"

// The native type of T has to hold -6 % 3 - 1, which is -1.
newtype T = x: int | -6 % 3 - 1 <= x < 100

method Main() {
  var t: T := -1;
  print t, "\n";
}
