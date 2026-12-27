// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

datatype Instr = Branch(m: nat)

predicate WellTyped(ii: seq<Instr>, typing: seq<nat>) {
  forall pc :: 0 <= pc < |ii| ==>
    match ii[pc]
    case Branch(n) =>
      typing[pc + n] == typing[pc] // error: index out of range
}

ghost predicate P(x: int)

ghost function F(x: int): int

// The variable of a binding guard
ghost predicate Guarded() {
  forall i :: P(i) ==> if x :| P(x) then F(i + x) == F(i) else true
}

// Variables declared in statements
ghost predicate InStatements() {
  forall i :: P(i) ==>
    assert true by {
      var k := 1;
      if j :| P(j) {
        assert F(i + j) + F(i + k) == F(i + k) + F(i + j);
      }
    }
    F(i) == 0
}

datatype D = A(n: nat) | B(m: nat)

ghost function G(i: nat, n: nat): nat

// G(i, n) uses the variable of a case
ghost predicate Constant(d: D) {
  forall i: nat :: match d case A(n) => G(i, n) == n case B(m) => true
}

// G(i, 0) loops with G(i + n, 0), so the induction hypothesis has no trigger
lemma {:induction i} Induction(i: nat, d: D)
  ensures match d case A(n) => G(i, 0) <= G(i, 0) + G(i + n, 0) case B(m) => true
{
}
