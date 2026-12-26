// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"

// The proofs in these constants contain only statements that are allowed in a proof.

lemma Square(n: int) ensures n * n >= 0 { }
ghost method Choose() returns (r: int) ensures r > 0 { r := 1; }

const Assignments: int := assert true by { var i := 3; i := 4; assert i == 4; } 3
const LemmaCall: int := assert 5 * 5 >= 0 by { Square(5); } 3
const Loop: int := assert true by { var i := 3; while i > 0 decreases i { i := i - 1; } assert i <= 0; } 3
const Forall: int := assert forall n: int :: n * n >= 0 by { forall n: int { Square(n); } } 3
const Calc: int := calc { 5 * 5 >= 0; { Square(5); } true; } 3
const Local: int := var y := 3; assert y > 0 by { var z := y; assert z == 3; } y
ghost const GhostLocal: int := var y := 3; assert y > 0 by { var z := y; assert z == 3; } y

method Use() {
  assert Local == 3 && GhostLocal == 3;
}

const WrongAssertion: int := assert true by { var i := 3; assert i == 4; } 3 // error
const WrongConclusion: int := assert 1 > 2 by { Square(5); } 3 // error
const WrongLoop: int := assert true by { var i := 3; while i > 0 decreases i { } } 3 // error
