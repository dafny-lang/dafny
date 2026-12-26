// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %exits-with 4 %verify --type-system-refresh=false --general-newtypes=false --general-traits=legacy "%s" >> "%t"
// RUN: %run --allow-deprecation "%S/Inputs/git-issue-6786-dropped-run.dfy" >> "%t"
// RUN: %diff "%s.expect" "%t"

// A "for" loop, an "if" or "while" with cases, or a label that a refining module added took the place of the next
// inherited statement. The postcondition of the refined module was still assumed.

abstract module A {
  method M() returns (r: int)
    ensures r == 1
  {
    var x: int;
    x := 1;
    r := x;
  }
}

// Each of the added postconditions holds only if "x := 1;" is lost.
module IfCase refines A {
  method M() returns (r: int)
    ensures r == 0  // error
  {
    var x := 0;
    if { case true => { } }
  }
}

module WhileCase refines A {
  method M() returns (r: int)
    ensures r == 0  // error
  {
    var x := 0;
    while decreases 0 { case false => { } }
  }
}

module For refines A {
  method M() returns (r: int)
    ensures r == 0  // error
  {
    var x := 0;
    for i := 0 to 1 { }
  }
}

module LabeledFor refines A {
  method M() returns (r: int)
    ensures r == 0  // error
  {
    var x := 0;
    label L: for i := 0 to 1 { }
  }
}

module AddedLabel refines A {
  method M() returns (r: int)
    ensures r == 0  // error
  {
    var x := 0;
    label L: assert true;
  }
}

// The added statements do not make the rest of the body vacuous.
abstract module Reachable {
  method M(b: bool) returns (r: int)
    ensures r == 1
  {
    var x: int;
    x := 1;
    if b { }
    r := x;
  }
}

module Vacuity refines Reachable {
  method M... {
    var x := 0;
    if { case true => { } }
    while decreases 0 { case false => { } }
    for i := 0 to 1 { }
    label L: assert x == 0;
    ...;
    assert r == 1;
    assert false;  // error
  }
}
