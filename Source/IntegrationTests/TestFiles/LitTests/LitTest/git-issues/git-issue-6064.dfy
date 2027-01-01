// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// The issue's example: the ensures clause reads x only when b holds, which is when the body assigns it.
method Guarded(b: bool) {
  var x: int;
  opaque
    ensures b ==> x == 8
  {
    if b {
      x := 8;
    }
  }
}

// After the block, x is definitely assigned wherever the ensures clause reads it.
method ReadAfter() returns (r: int) {
  var x: int;
  var found := false;
  opaque
    ensures found ==> x == 8
  {
    if * {
      x := 8;
      found := true;
    }
  }
  r := 0;
  if found {
    r := x;
  }
}

method NotAssigned(b: bool) {
  var x: int;
  opaque
    ensures x == 8 // error (twice): unless b holds, x is not definitely assigned at the end of the block and need not be 8
  {
    if b {
      x := 8;
    }
  }
}

method ReadAfterWithoutPromise(b: bool) returns (r: int) {
  var x: int;
  opaque
    ensures b ==> x == 8
  {
    x := 8;
  }
  r := x; // error: the block promises x only when b holds
}

method Promised(b: bool) returns (r: int) {
  var x: int;
  opaque
    ensures assigned(x)
    ensures b ==> x == 8
  {
    x := 8;
  }
  r := x;
}

// A read inside a quantifier need not make x definitely assigned after the block.
method ReadUnderQuantifier(s: set<int>) returns (r: int) {
  var x: int;
  opaque
    ensures forall i :: i in s ==> x == 8
  {
    x := 8;
  }
  r := x; // error
}

// An out-parameter that the clauses read only under a condition is not definitely assigned at the return.
method OutParameter(b: bool) returns (r: int) {
  opaque
    ensures b ==> r == 8
  {
    r := 8;
  }
} // error

// dafny#6363: the block tells nothing about whether c was definitely assigned before it.
method AssignedBefore() {
  var c: int;
  ghost var wasAssigned := assigned(c);
  opaque
    ensures c == 1
  {
    c := 1;
  }
  assert wasAssigned; // error
}

// A variable that is definitely assigned before the block stays so.
method AssignedBeforeStays() returns (r: int) {
  var x: int;
  x := 1;
  opaque {
    x := 2;
  }
  r := x;
}

// A read in a calc in an ensures clause is checked once.
method Calc(b: bool) {
  var x: int;
  opaque
    ensures (calc == { x; x; } true) // error
  {
    if b {
      x := 1;
    }
  }
}

// A read in an assert-by statement in an ensures clause is checked once.
method AssertBy(b: bool) {
  var x: int;
  opaque
    ensures (assert x == x by { } true) // error
  {
    if b {
      x := 1;
    }
  }
}

datatype D = A(n: int) | B

// The statements in an ensures clause, here a match and a forall statement in a by block, are translated once.
method StatementsInClause(d: D, s: set<int>) returns (r: int) {
  r := 0;
  opaque
    ensures r >= 0 && (assert true by {
      match d {
        case A(k) =>
        case B =>
      }
      forall i | i in s
        ensures i in s
      {
      }
    } true)
  {
    r := 1;
  }
}

lemma Use(y: int) {
}

// A read in a statement in an ensures clause makes x definitely assigned after the block, too.
method ReadInStatement() returns (r: int) {
  var x: int;
  opaque
    ensures (Use(x); true)
  {
    x := 1;
  }
  r := x;
}

// A variable that the block does not change is checked after the block, as usual: the assert statement reads x only
// when b holds.
method NotChanged(b: bool) {
  var x: int;
  if b {
    x := 1;
  }
  opaque
    ensures (assert b ==> x == 1; true)
  {
  }
}

opaque predicate P(n: int) {
  n > 0
}

// The same where the ensures clause reads x only when P(n) holds, which implies n > 0 after the reveal statement.
method NotChangedReveal(n: int) {
  var x: int;
  if n > 0 {
    x := 1;
  }
  opaque
    ensures P(n) ==> (reveal P(); x == x)
  {
  }
}

type Positive = x: int | 0 < x witness *

// After the block, a variable that the block makes definitely assigned has a value of its type.
method TypeAfterBlock() {
  var x: Positive;
  opaque
    ensures assigned(x)
  {
    x := 2;
  }
  assert x > 0;
}
