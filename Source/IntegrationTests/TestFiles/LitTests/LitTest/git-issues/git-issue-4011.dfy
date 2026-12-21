// RUN: %testDafnyForEachCompiler "%s"

method Main() {
  var m := multiset{false, true}[true := 0];
  print multiset{m} == multiset{multiset{false}}, "\n";
}
