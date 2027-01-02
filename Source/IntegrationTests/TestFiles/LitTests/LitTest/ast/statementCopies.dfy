// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s" -- --warn-missing-constructor-parentheses

predicate Q<T(!new)>(y: T)

datatype Option<T> = None | Some(value: T) {
  predicate IsFailure() { None? }
  function Extract(): T requires Some? { value }
}

const K := 3

function Guarded<T(!new)>(t: T, o: Option<T>, n: int): int
  requires (assert true by {
    if { case y: T :| Q(y) => assert Q(y); case true => }
    forall y: T {:trigger Q(y)} | Q(y) ensures Q(y) { }
    var (a, b) := (t, t);
    match o { case Some(x) => assert o.value == x; case None() => }
    match n { case K => assert n == K; case _ => }
    Lemma(t);
  } true)
{
  0
}

lemma Lemma<T>(t: T) {
}

// {:autoReq} copies the precondition with T := int
function {:autoReq} CallsGuarded(n: int, o: Option<int>): int {
  Guarded(n, o, n)
}

function Locals(x: nat): int
  requires (assert true by {
    var i := x;
    for k := 0 to x { break; }
    forall y: int | Q(y) ensures Q(y) { }
  } true)
{
  0
}

// {:autoReq} copies the precondition of Locals into this one for each call, and the own i and k of this one get the
// Boogie names that the variables of the original got
function {:autoReq} CallsLocals(x: nat): int
  requires (assert true by { var i, k := true, true; assert i && k; } true)
{
  Locals(x) + Locals(x + 1)
}

// the default value of BindingGuard takes the first number for its by blocks, so that y in its precondition and y in
// the second by block of CallsBindingGuard get the same Boogie name, and {:autoReq} puts the copy of the former first
function BindingGuard(a: int, d: bool := (assert true by { } true)): int
  requires (assert true by { if y: nat :| Q(y) { } } true)
{
  0
}

function {:autoReq} CallsBindingGuard(a: int): int
  requires (assert true by { if y: int :| y < 0 && Q(y) { assert false; } } true)
  requires BindingGuard(a, true) == 0
{
  0
}

// the check that the postcondition is well-formed copies the quantifier's body
lemma AssignOrReturn()
  ensures forall i: int | Q(i) :: assert true by { var v :- assert Some(i); assert v == i; } true
{
}

// the verifier copies the body into the predicate's definition axiom, and the assert checks its expression twice, so
// the check that the quantifier's body is well-formed copies it twice
ghost predicate TwoCopies(o: Option<int>) {
  assert (forall i: int | Q(i) :: assert true by { match o { case Some(_) => case None() => } } true) by { }
  true
}

// the check that the quantifier's body is well-formed copies it, and the copy reports the failing assertion
ghost predicate G() {
  forall i: int | Q(i) :: assert true by {
    if * { }
    if y: int :| Q(y) && Q(y + 1) { assert Q(y + 1); }
    while * decreases 1 { break; }
    for j := i to * invariant i <= j decreases 1 { assert j == i + 1; break; }
  } true
}

// the copy keeps the invariants of a for loop, so its check reports the one that fails on entry
ghost predicate Invariant() {
  forall i: int | Q(i) :: assert true by { for j := i to i + 1 invariant j == i + 1 { } } true
}

// the match flattener clones the case, whose k then has no syntactic type, and the check of the quantifier copies it
ghost function Cloned(o: Option<int>): bool {
  match o
  case Some(_) => forall i: int | Q(i) :: assert true by { var k := i; assert k == i; } true
  case None() => true
}

// the copy keeps what stands in for the body of this loop, so its check reaches and reports the failing assertion
ghost predicate H() {
  forall i: int | Q(i) :: assert true by {
    for j := i to i + 1 invariant i <= j <= i + 1
    assert false;
  } true
}

module DefaultValue {
  function WithDefault(x: int, n: int := (assert true by { var k := x; while k < x + 1 } 0)): int {
    n
  }
}

// a call from another module copies the default value after its loop got what stands in for its body
function CallsWithDefault(): int {
  DefaultValue.WithDefault(3)
}

class C {
  var f: int
}

// the check of the postcondition copies the quantifier's body, whose loop runs in the earlier state, which it cannot
// change
method Old(c: C)
  ensures old(forall i: int | Q(i) :: assert true by { while false invariant c.f == c.f } true)
{
}

// the check of the precondition copies the quantifier's body, whose loop is not in the iterator's body
iterator Iter()
  requires forall i: int | Q(i) :: assert true by { for j := 0 to 1 { } } true
{
}

function WithLabel(a: int, d: bool := (assert L: a == a; true)): bool {
  d
}

// the check of the quantifier copies the default value of WithLabel, whose L must not take the state that M1 records
method Reveal(c: C)
  modifies c
{
  c.f := 0;
  assert M1: c.f == 0;
  c.f := 1;
  assert forall i: int :: WithLabel(i) || Q(i);
  reveal M1;
  assert false;
}
