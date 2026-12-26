// RUN: %exits-with 4 %verify --allow-warnings --rprint "%t.rprint.dfy" "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %OutputCheck --file-to-check "%t.rprint.dfy" "%s"

// To break a matching loop, the trigger generator gives a quantifier triggers with terms that no trigger may contain,
// as i + 1 in F(i + 1), and the verifier binds a variable to each such term in its translation of the quantifier, which
// replaces just the same Boogie term with it. Each assertion below would follow if the variable replaced a term that
// means something else, or its definition assumed more than the term means, and all assumptions are satisfiable.

class C { var f: int }
newtype Byte = x | 0 <= x < 256
function F(x: int): int
function F2(x: int, y: int): int
function G(x: Byte): int
function G8(x: bv8): bv8
function Half(x: int): int
  requires 0 <= x
  ensures 0 <= Half(x) <= x
{
  x / 2
}
predicate NonNeg(x: int) { 0 <= x }
ghost predicate P(j: int)
ghost predicate Q(j: int)
ghost predicate R(j: int)

// old reads c.f in another state
// CHECK: assume \{:axiom\} forall i: int /\*\{:_trigger F\(i \+ c\.f\), F\(i\)\}\*/ /\*\{:_named i \+ c\.f\}\*/ ::
method InOld(c: C)
  requires c.f == 0
  modifies c
{
  c.f := 1;
  assume {:axiom} F(0) == 7 && F(1) == 0;
  assume {:axiom} forall i :: F(i) <= F(i + c.f) || old(F(i + c.f)) == 7;
  assert false;
}

// The variable's definition must not assume that Half's precondition holds for every i
method CanCall() {
  assume {:axiom} F(0) == 0 && F(-1) == 0;
  assume {:axiom} forall i :: NonNeg(i) ==> F(i) <= F(i + Half(i));
  assert false;
}

lemma Lem(c: C, x: int)
  requires c.f == 0
  ensures F(x) <= F(x + old(c.f))
{
}

// In the forall statement's postcondition, old is the state before the statement, but not in its range
method InForallStatement(c: C)
  requires c.f == 1
  modifies c
{
  c.f := 0;
  assume {:axiom} F(0) == 7 && F(1) == 0;
  forall x | 0 <= x < 1 {
    Lem(c, x);
  }
  assert false;
}

ghost function Lam(i: int): int ~> int

// The lambda reads c.f when it is applied, after c.f changed
method InLambda(c: C)
  modifies c
{
  c.f := 1;
  assume {:axiom} F(0) == 7 && F(1) == 0;
  assume {:axiom} forall i :: F(i) <= F(i + c.f) || Lam(i) == ((x: int) reads c => F(i + c.f));
  c.f := 0;
  assume {:axiom} Lam(0).requires(0) && Lam(0)(0) == 7;
  assert false;
}

// The variable is defined for the whole quantifier, which is right wherever the term occurs in it, as in a nested
// quantifier's range
method NestedRange(c: C) {
  assume {:axiom} c.f == 1 && F(0) == 1 && F(1) == 0 && F(5) == 3;
  assume {:axiom} forall i :: forall j {:trigger F2(i, j)} | j == 2 && F(i) <= F(i + c.f) :: F2(i, j) == 0;
  assume {:axiom} F2(0, 2) == 1;
  assert false;
}

// A variable of type Byte would make b + 1 a Byte also where it is not evaluated
method VariableType() {
  assume {:axiom} exists b: Byte :: (b == 255 || G(b) <= G(b + 1)) && b == 255;
  assert false;
}

// The int term if b then 1 else 0 is not the bv8 one
lemma LiteralTypes(b: bool)
  requires forall i, k :: F2(i, k) <= F2(i + 1, if b then 1 else 0) || G8(if b then 1 else 0) == 3
{
}

datatype Option<T> = None | Some(value: T)
datatype Px = Px(x: int)
datatype Qy = Qy(y: int)
datatype D = A | B

// The variable's definition must not make the CanCall assumptions of p.value.x and q.value.y say that None.value is
// both a Px and a Qy, once F(0) instantiates the quantifier
lemma NestedDestructors(p: Option<Px>, q: Option<Qy>)
  requires p == None && q == None
  requires forall i :: p.Some? && q.Some? ==> F(i) <= F(i + p.value.x + q.value.y)
{
  var _ := F(0);
  assert false;
}

// Nor where &&, ||, ==>, if or match guards the term
lemma InFormula(p: Option<Px>, q: Option<Qy>, d: D)
  requires p == None && q == None && d == B
  requires forall i :: (p.Some? && q.Some? && F(i) <= F(i + p.value.x + q.value.y)) <==> P(i)
  requires forall i :: (!(p.Some? && q.Some?) || F(i) <= F(i + p.value.x + q.value.y)) <==> Q(i)
  requires forall i :: (p.Some? && q.Some? ==> F(i) <= F(i + p.value.x + q.value.y)) <==> R(i)
  requires forall i :: F(i) <= (if p.Some? && q.Some? then F(i + p.value.x + q.value.y) else 0) + F(i)
  requires forall i {:split false} :: (p.Some? && q.Some? ==> F(i) <= F(i + p.value.x + q.value.y)) &&
                                      F(i) <= (match d case A => F(i + p.value.x + q.value.y) case B => 0) + F(i)
{
  var _ := F(0);
  assert false;
}

trait Animal {}
class Cat extends Animal {}
class Dog extends Animal {}

// The trigger generator's term equality ignores the type that a type test tests, so two such terms in one formula would
// share the first one's definition, which makes even an assumption stronger
method TypeTestsInOneFormula(o: Animal)
  requires o is Cat
{
  assume {:axiom} F(0) == 1 && F(1) == 2 && Q(0);
  assume {:axiom} forall i :: Q(i) ==> F(i) <= F(i + (if o is Cat then 1 else 0)) - F(i + (if o is Dog then 1 else 0));
  assert false;
}

// The variable replaces i + Half(i) also where the quantifier evaluates it only sometimes, and its CanCall assumption
// keeps its guard
method CallInBranch() {
  assume {:axiom} F(0) == 0 && F(-1) == 0;
  assume {:axiom} forall i :: F(i) <= (if NonNeg(i) then F(i + Half(i)) else F(i));
  assert false;
}

// And b + 1, whose variable has no type constraint that b + 1 does not meet for b == 255
method TypeInBranch() {
  assume {:axiom} G(255) == 1;
  assume {:axiom} forall b: Byte {:trigger G(b)} :: b < 255 ==> G(b) <= G(b + 1);
  assert forall b: Byte :: G(b) <= (if b < 255 then G(b + 1) else 0);
}

// The loop runs through s[j + 1] too, whose term the trigger generator does not name, so neither part gets a trigger
lemma SplitParts(s: seq<int>)
  requires forall i, j :: 0 <= j < |s| - 1 ==> F2(i, j) <= F2(i + 1, s[j + 1]) && F2(i, j) <= F2(i + 2, s[j + 1])
{
}

// The nested quantifier uses i + 1 too, which the variable of the enclosing quantifier replaces there as well
ghost predicate FirstDescent(a: seq<int>) {
  exists i :: 0 <= i < |a| - 1 && a[i] > a[i + 1] && (forall j {:trigger a[j]} :: 0 <= j < i ==> a[j] <= a[i + 1])
}

// The middle and the innermost quantifier both use x + 1, which the outermost quantifier binds a variable to
ghost predicate Deep() {
  forall x :: F(x) <= 0 || (forall y :: P(y) ==> F(x + 1) > 0 || (forall z :: P(z) ==> F(x + 1) > z))
}

// The nested quantifier does not use i - 1, and keeps the trigger that the trigger generator selects for it
// CHECK: forall m: int \{:trigger s\[m\]\}
ghost predicate Sorted(s: seq<int>) {
  forall i | 0 < i < |s| :: s[i - 1] <= s[i] || (forall m | 0 <= m < i :: s[m] <= s[i])
}

// The nested quantifier uses i - 1 too, before the enclosing quantifier does
ghost predicate NestedFirst(s: seq<int>) {
  forall i | 0 < i < |s| :: (forall m | 0 <= m < i :: s[m] <= s[i - 1]) || s[i - 1] <= s[i]
}

// The term mentions the variable of a negated exists, which each instance of the enclosing quantifier instantiates, so
// the warning says how to break the loop
ghost predicate InnerNegatedExists() {
  forall i :: F(i) <= 0 || !(exists j :: P(j) && F(i + j) <= 0)
}

// Naming the term in a forall inside an exists would not break the loop, as the solver gives j a new value in each
// instance of the exists, so the warning does not suggest it
method InnerBinder() {
  assume {:axiom} P(0) && P(1);
  assume {:axiom} exists i :: forall j {:trigger P(j)} :: P(j) ==> F(i) <= F(i + j);
  assert false;
}
