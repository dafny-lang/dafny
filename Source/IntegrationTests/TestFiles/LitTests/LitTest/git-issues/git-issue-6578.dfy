// RUN: %testDafnyForEachResolver --expect-exit-code=2 "%s"

lemma InfinitelyManyMaps() {
  var S := set m: map<bool, int> | true in m; // error: S is not finite
}

lemma FinitelyManyMaps() {
  var S := set m: map<bool, char> | true in m;
}

class C { }

lemma FiniteDomain() {
  var M := map c: C | true :: 5;
}
