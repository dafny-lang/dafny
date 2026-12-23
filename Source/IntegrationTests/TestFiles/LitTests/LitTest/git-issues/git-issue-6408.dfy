// RUN: %testDafnyForEachResolver "%s"

method M(a: int, b: int) {
  assert {3, 2, 1} in map[{1, 2, 3} := 7];
  assert {b, a} in map[{a, b} := 7];
  assert iset{2, 1} in map[iset{1, 2} := 7];
  assert multiset{3, 2, 1} in map[multiset{1, 2, 3} := 7];
  assert {{{1, 3}}, {{2, 0}}} in map[{{{0, 2}}, {{3, 1}}} := 7];
  var x := map[{1, 2} := 7][{2, 1}];
}

method Requires(S: set<set<int>>) requires {2, 1} in S {
  assert {1, 2} in S;
}

// The sorted copy of {x} is {x} itself, which s equals (s and {x} sort alike against y)
method NestedSingleton(x: int, y: set<int>) {
  var s := {x};
  assert {y, {x}} in map[{s, y} := 7];
}

const C := {3, 2, 1}

method Constant() {
  assert C in {{1, 2, 3}};
}

class K {
  const k: int
  const D := {k, 1}

  method InstanceConstant() {
    assert {1, k} in {D};
  }
}

lemma Quantified(S: set<int>, m: map<set<int>, int>, k: int) requires k in S && forall i | i in S :: {i, i + 1} in m
  ensures {k + 1, k} in m {}

// Displays keep their source order, so the callee's {u, v} is the caller's {src, dst}
lemma UseEdge(E: set<set<int>>, u: int, v: int) requires {u, v} in E {}

method Caller(E: set<set<int>>, src: int, dst: int) requires {src, dst} in E {
  UseEdge(E, src, dst);
}

// The CanCalls of lambdas and of quantifiers without triggers omit order equations, on which z3 would loop
function Ranges(n: nat): seq<set<int>> { seq(n, i => {i, i + 1}) }

function Guarded(n: nat): seq<int> { seq(n, i requires (var j := i; {j, j + 1} != {}) => i) }

lemma GuardedAt(n: nat, i: nat) requires i < n ensures Guarded(n)[i] == i {}

ghost predicate Consecutive(S: set<int>) { exists i {:nowarn} :: S == {i, i + 1} }

lemma ConsecutiveAt(n: nat, i: nat) requires i < n && Consecutive({0, 1}) ensures i + 1 in Ranges(n)[i] {}

// A lambda translates alike whatever its free variable is
ghost function Partial(a: int): int --> int { y requires {a, y} != {} => y }

lemma PartialUnfolds(s: seq<int>) requires |s| > 0 ensures Partial(s[0]) == (y requires {s[0], y} != {} => y) {}
