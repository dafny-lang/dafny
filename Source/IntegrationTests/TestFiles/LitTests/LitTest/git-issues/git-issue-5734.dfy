// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s" -- --reads-clauses-on-methods

method M(x: int, y: int, r: set<object>, s: set<object>, t: set<object>)
  reads r
  modifies s
  decreases x
{
  M(y, x, t, t, t) by {
    assume t <= r; // for the reads check
    assume t <= s; // for the modifies check
    assume 0 <= y < x; // for the termination check
  }
}

method N(x: int, y: int, r: set<object>, s: set<object>, t: set<object>)
  reads r
  modifies s
  decreases x
{
  N(y, x, t, t, t) by {} // the same checks fail without the proof
}

method Callee() returns (r: int)

method Index(a: array<int>, i: int)
  modifies a
{
  a[i] := Callee() by {
    assume 0 <= i < a.Length; // for the index check
  }
}

method IndexWithoutProof(a: array<int>, i: int)
  modifies a
{
  a[i] := Callee() by {} // the index check fails without the proof
}
