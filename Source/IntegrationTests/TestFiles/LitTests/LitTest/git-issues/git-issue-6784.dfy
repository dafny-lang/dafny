// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"

// The verifier checks that each line of a calculation is well-formed, starting from the line below the last `<==` step,
// or from the first line if there is none.

function G(n: nat): int
  requires n < 100
{ 1 }

predicate P(x: int) { true }

method EndsInTrue() {
  calc { G(200) > 0; == true; }  // error: precondition of G
}

method BetweenReverseSteps() {
  calc { P(0); <== G(200) > 0; <==> P(1); <== P(2); }  // error: precondition of G
}

// The first two steps are `<==`, which the last line `true` makes the default operator.
method BelowReverseSteps() {
  calc { P(0); P(1); G(200) > 0; == true; }  // error: precondition of G
}

// The first line calls F in F's own postcondition.
function F(n: int): int
  ensures calc { F(n) == 7; == true; } false  // error: termination of F
{ 1 }

opaque predicate Small(n: nat) { n < 100 }

// Below the line where the checks start, they go down, so a hint helps the line below it.
method HintAbove(n: nat)
  requires Small(n)
{
  calc { n == n; == { reveal Small(); } G(n) > 0; == true; }
  calc { P(0); <== n == n; == { reveal Small(); } G(n) > 0; == true; }
}
