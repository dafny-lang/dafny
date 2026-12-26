// RUN: %exits-with 2 %verify --allow-deprecation "%s" > "%t"
// RUN: %exits-with 2 %verify --type-system-refresh=false --general-newtypes=false --general-traits=legacy --allow-deprecation "%s" >> "%t"
// RUN: %exits-with 4 %verify --allow-deprecation "%S/Inputs/git-issue-6786-captured-vacuity.dfy" >> "%t"
// RUN: %run --allow-deprecation "%S/Inputs/git-issue-6786-captured-run.dfy" >> "%t"
// RUN: %diff "%s.expect" "%t"

// A variable that a refining method declares could capture a name in the inherited code, which was not verified again.

abstract module A {
  const k: int := 1
  function F(x: int): int { x }
  datatype D = D(d: int)
  class C {
    var f: int
    method Field() returns (r: int)
      ensures r == f
    {
      r := f;
    }
    static function One(): int { 1 }
  }
  method Parameter(x: int) returns (r: int)
    ensures r == x
  {
    r := x;
  }
  method Guard(x: int) returns (r: int)
    ensures r == x
  {
    r := 0;
    if * {
      r := x;
    } else {
      r := x;
    }
  }
  method Constant() returns (r: int)
    ensures r == 1
  {
    r := k;
  }
  method Function() returns (r: int)
    ensures r == 1
  {
    r := F(1);
  }
  method Constructor() returns (r: int)
    ensures r == 1
  {
    r := D(1).d;
  }
  method TypeName() returns (r: int)
    ensures r == 1
  {
    r := C.One();
  }
  method Outer() returns (r: int)
    ensures r == 1
  {
    var x := 1;
    {
      r := x;
    }
  }
  method Loop(x: int) returns (r: int)
    ensures r == x
  {
    r := 0;
    var n := 0;
    while n < 1
      invariant n == 0 || r == x
    {
      r := x;
      n := n + 1;
    }
  }
  method Lambda(x: int) returns (r: int)
    ensures r == x
  {
    var f := (y: int) => x;
    r := f(0);
  }
}

module B refines A {
  class C ... {
    method Field() returns (r: int) {
      var f := 0;  // error
    }
  }
  method Parameter(x: int) returns (r: int) {
    var x := 0;  // error
  }
  method Guard(x: int) returns (r: int) {
    ...;
    if x :| x == 0 {  // error
    } else {
      var x := 0;  // error
    }
  }
  method Constant() returns (r: int) {
    var k := 2;  // error
  }
  method Function() returns (r: int) {
    var F := (x: int) => 2;  // error
  }
  method Constructor() returns (r: int) {
    var D := (d: int) => Two();  // error
  }
  method TypeName() returns (r: int) {
    var C := new Other();  // error
  }
  method Outer() returns (r: int) {
    ...;
    {
      var x := 2;  // error
    }
  }
  method Loop(x: int) returns (r: int) {
    ...;
    while ... {
      var x := 2;  // error
    }
  }
  method Lambda(x: int) returns (r: int) {
    var (x, z) := (2, 3);  // error
  }
  function Two(): D { D(2) }
  class Other {
    constructor () { }
    function One(): int { 2 }
  }
}

// The name is captured in a module that refines the refining module.
module M refines A { }
module N refines M {
  method Parameter(x: int) returns (r: int) {
    var x := 0;  // error
  }
}
