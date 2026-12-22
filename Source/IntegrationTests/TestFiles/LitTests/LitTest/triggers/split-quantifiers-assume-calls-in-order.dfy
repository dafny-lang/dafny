// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// In each quantifier, matching loops give the middle conjunct other triggers than the first and last one, which the
// trigger generator joins into one part ahead of it

ghost predicate P(x: int) { true }

// Without its precondition, the definition gives false
ghost function Bad(n: int): int
  requires n > 0
{
  if n <= 0 then Bad(n) + 1 else 0
}

// The middle conjunct guards the call
ghost predicate G(n: int) {
  forall x :: P(x) ==> n >= 0 && (P(x + 1) ==> n > 0) && Bad(n) == 0
}

ghost predicate H(n: int) {
  exists x :: P(x) && (n < 0 || (P(x + 1) && n <= 0) || Bad(n) == 0)
}

lemma Forall()
  ensures false // error: postcondition might not hold
{
  assert P(5);
  var g := G(0);
}

lemma Exists()
  ensures false // error: postcondition might not hold
{
  assert P(5) && P(6);
  var h := H(0);
}

// Where the middle conjunct holds, the call is still assumed to be well defined
lemma Holds()
  ensures G(1)
{
}

ghost predicate Small(x: int) { x < 100 }
ghost function Double(y: int): int { 2 * y }
ghost function Next(y: int): int { y + 1 }

// The middle conjunct's calls wait only for the first conjunct, not also for the last one, whose calls wait for them
lemma Order()
{
  assert forall x :: Small(x) ==> x < 100 && Double(x + 1) == Double(x) + 2 && Next(x + 1) == x + 2;
}

ghost predicate Q(x: int) { true }

// The first conjunct guards the call in the middle one, and without the matching loop rewrite joins the last one
ghost predicate L(m: int) {
  forall x {:matchinglooprewrite false} :: P(x) ==>
    && (Q(x) && Q(x + 1) ==> m > 0)
    && Bad(m) == 0
    && (Q(x) && Q(x + 1) ==> m >= 0)
}

lemma Lead()
  ensures false // error: postcondition might not hold
{
  assert P(5);
  var l := L(0);
}

ghost predicate L2(m: int) {
  exists x {:matchinglooprewrite false} :: P(x) && (
    || (Q(x) && Q(x + 1) && m <= 0)
    || Bad(m) == 0
    || (Q(x) && Q(x + 1) && m < 0))
}

lemma LeadExists()
  ensures false // error: postcondition might not hold
{
  assert P(5);
  var l := L2(0);
}

ghost function Pow2(x: nat): nat { if x == 0 then 1 else 2 * Pow2(x - 1) }
ghost function Inc(y: int): int requires 0 < y { y + 1 }

// The first conjunct holds by induction, for each x, and guards the last one's call
lemma PerValue()
  ensures forall x: nat {:induction x} :: 0 < Pow2(x) && (P(x) && P(x + 1) ==> true) && Inc(Pow2(x) + 0) == Pow2(x) + 1
{
}

class C { }

ghost predicate S(o: C) { true }
ghost predicate F(i: int) { false }
ghost predicate R(o: C, y: int) { true }

ghost function Fresh(o: C, k: int): int
  reads **
  requires allocated(o)
{
  if !allocated(o) then Fresh(o, k) + 1 else 0
}

// The quantifier's range gives the call in the middle conjunct the allocatedness it needs
ghost predicate A()
  reads **
{
  forall o: C, i: int :: S(o) ==>
    && (F(i) || i == i)
    && (if F(i) && F(i + 1) then R(o, Fresh(o, i + 0)) else R(o, Fresh(o, i + 0)))
    && (F(i) || i != i)
}

method Allocated()
  ensures false // error: postcondition might not hold
{
  label L:
  var d := new C;
  assert S(d) && !F(0) && !F(1);
  ghost var b := old@L(A());
}

// As in Forall, but over objects, in a predicate without a heap
ghost predicate N(s: set<C>, n: int) {
  forall o: C, i: int | o in s :: R(o, i) ==> n >= 0 && (R(o, i + 1) ==> n > 0) && Bad(n) == 0
}

lemma NoHeap(o: C)
  ensures false // error: postcondition might not hold
{
  assert R(o, 5);
  var b := N({o}, 0);
}
