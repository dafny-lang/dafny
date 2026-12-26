// RUN: %exits-with 2 %verify "%s" > "%t"
// RUN: %exits-with 2 %verify --type-system-refresh=false --general-newtypes=false --general-traits=legacy "%s" >> "%t"
// RUN: %exits-with 4 %verify --allow-deprecation "%S/Inputs/git-issue-6786-types-value.dfy" >> "%t"
// RUN: %run --allow-deprecation "%S/Inputs/git-issue-6786-types-run.dfy" >> "%t"
// RUN: %diff "%s.expect" "%t"

// A refining method that gives a value to an inherited local variable could also change its type. The inherited code was
// not verified again, although it may rely on the type.

abstract module A {
  datatype D = D(x: int)
  type T(0)
  type E(0)
  class C { }
  method Wide() returns (r: int)
    ensures r >= 0
  {
    var x: nat :| true;
    r := x;
  }
  method Narrow() returns (r: int)
    ensures r == -1
  {
    var x: int;
    x := -1;
    r := x;
  }
  method Unrelated() returns (r: bool)
    ensures r
  {
    var x: int := *;
    r := x + 1 > x;
  }
  method Inferred() returns (r: bool)
    ensures r
  {
    var x :| x == 3;
    r := x + 1 > x;
  }
  method Null(c: C) returns (r: bool)
    ensures r
  {
    var x: C :| true;
    var y: C? := x;
    r := y != null;
  }
  method Inner() {
    var x: seq<nat> := *;
  }
  method Replaced() {
    var x: T := *;
  }
  method Constrained() {
    var x: E := *;
  }
  method Second() {
    var x: int, y: nat := *, *;
  }
}

module B refines A {
  type T = int
  type E = nat
  method Wide() returns (r: int) {
    var x: int := -1;  // error: nat
  }
  method Narrow() returns (r: int)
    ensures false
  {
    var x: nat := 0;  // error: int
  }
  method Unrelated() returns (r: bool) {
    var x: bv1 := 1;  // error: int
  }
  method Inferred() returns (r: bool) {
    var x := 3 as bv2;  // error: int
  }
  method Null(c: C) returns (r: bool) {
    var x: C? := null;  // error: C
  }
  method Inner() {
    var x: seq<int> := [-1];  // error: seq<nat>
  }
  method Replaced() {
    var x: nat := 1;  // error: T
  }
  method Constrained() {
    var x: int := 1;  // error: E
  }
  method Second() {
    var x: int, y: int := 1, 2;  // error: nat
  }
}
