// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"

// Loops without a `decreases` clause in proofs outside of the bodies of methods and iterators.

// ----- the inferred decreases clause suffices

function Body(n: nat): nat {
  assert true by {
    var i := n;
    while i > 0 invariant i >= 0 { i := i - 1; }
    assert i == 0;
  }
  n
}

function Guards(s: set<int>, q: seq<int>, r: real): int {
  assert true by {
    var i, t, p := 0, s, q;
    while i < |q| && q[i] != 3 { i := i + 1; }
    while i != 0 decreases if i < 0 then -i else i { i := if i < 0 then i + 1 else i - 1; }
    while t != {} { var x :| x in t; t := t - {x}; }
    while p != [] { p := p[1..]; }
  }
  0
}

function Nested(n: nat): nat {
  assert true by {
    var i := 0;
    while i < n {
      var j := 0;
      while j < i { j := j + 1; }
      i := i + 1;
    }
  }
  n
}

function InCalc(n: nat): nat {
  calc { n; { var i := n; while i > 0 { i := i - 1; } } n; }
  n
}

function InLambda(): nat -> nat {
  n => assert true by { var i := n; while i > 0 { i := i - 1; } } n
}

least predicate Least(n: nat) {
  assert true by { var i := n; while i > 0 { i := i - 1; } }
  n == 0 || Least(n - 1)
}

greatest predicate Greatest(n: nat) {
  assert true by { var i := n; while i > 0 { i := i - 1; } }
  Greatest(n + 1)
}

function ByMethod(n: nat): nat {
  assert true by { var i := n; while i > 0 { i := i - 1; } }
  n
} by method {
  var i := 0;
  while i < n invariant i <= n { i := i + 1; }
  return i;
}

const Constant: int := assert true by { var i := 3; while i > 0 { i := i - 1; } } 3
class Class {
  const Instance: int := assert true by { var i := 3; while i > 0 { i := i - 1; } } 3
}
datatype DefaultField = DefaultField(x: int := assert true by { var i := 3; while i > 0 { i := i - 1; } } 3)
type Constraint = x: int | assert true by { var i := 3; while i > 0 { i := i - 1; } } x == 0
newtype Witness = x: int | x == 3 witness assert true by { var i := 3; while i > 0 { i := i - 1; } } 3

method Specification(n: nat, x: int := assert true by { var i := 3; while i > 0 { i := i - 1; } } 3)
  requires assert true by { var i := n; while i > 0 { i := i - 1; } } n > 0
  ensures assert true by { var i := n; while i > 0 { i := i - 1; } } n > 0
{
}

// ----- a loop that need not terminate is still rejected

function NoProgress(n: nat): nat {
  assert false by {
    var i := n;
    while i >= 0 { } // error: cannot prove termination
  }
  n
}

function WrongDirection(n: nat): nat {
  assert true by {
    var i := n;
    while i > 0 { i := i + 1; } // error: cannot prove termination
  }
  n
}

function NothingToInfer(n: nat): nat {
  assert true by {
    var i, b := n, true;
    while b { b := i > 0; i := i + 1; } // error: cannot prove termination
  }
  n
}

const WrongConstant: int := assert true by { var i := 3; while i > 0 { } } 3 // error: cannot prove termination

// ----- an explicit decreases clause is not changed

function Explicit(n: nat): nat {
  assert true by {
    var i := n;
    while i > 0 decreases n { i := i - 1; } // error: decreases expression might not decrease
  }
  n
}
