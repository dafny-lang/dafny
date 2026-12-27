// RUN: %testDafnyForEachCompiler "%s"

method Main() {
  var m := multiset{false, true}[true := 0];
  assert m == multiset{false};
  print multiset{m} == multiset{multiset{false}}, " ", m in {multiset{false}}, "\n";
  print map[multiset{false} := 1][m], "\n";
}
