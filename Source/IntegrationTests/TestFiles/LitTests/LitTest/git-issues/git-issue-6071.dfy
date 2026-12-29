// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"

ghost predicate P(x: nat) { true }

lemma FromTheIssue() {
  var x: set<nat> :| |x| == 1 && forall e: nat | e in x :: P(e); // error: no candidate has one element
}

class Cell { var x: int }

method EmptySet() {
  ghost var s: set<Cell> :| forall c: Cell :: c in s ==> c.x == 0;
  if c: Cell :| c in s {
    assert c.x == 0;
  }
}

method TwoTerms(t: set<int>) {
  ghost var s: set<int> :| forall c: int, d: int :: c in s && d in t ==> c < d;
}

method SetComprehension() {
  ghost var s: set<int> :| (set c: int | c in s && c > 3 :: c) == s;
}
