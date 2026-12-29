// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"

// Each specification marked "error" calls its function with the function's own arguments. If the verifier assumed
// the CanCall of such a call, it would get the function's postconditions for free, so each "error" must be reported.

datatype D = Pair(x: int, y: int)

function Match(): D
  ensures match Match() { case Pair(a, b) => a >= 0 }
  ensures false  // error
{ Pair(0, 0) }

function Var(n: int): int
  ensures var i := 1; Var(n) == 0  // error
{ 1 }

datatype W = W(v: int) {
  const c: int := v
}

function Const(n: int): W
  ensures Const(n).c == 0
  ensures false  // error
{ W(0) }

function SeqInit(n: int): int
  ensures seq(1, i => SeqInit(n))[0] == 0
  ensures false  // error
{ 0 }

function SuchThat(): int
  ensures var x: int :| x == SuchThat(); true
  ensures false  // error
{ 1 }

function Zero(k: nat): int { 0 }

function Induction(n: int): int
  ensures forall k: nat {:induction k} {:trigger Zero(k)} :: Induction(n) == 1 || k == 0 || Zero(k) + Zero(k - 1) == 7  // error
{ 0 }

function Positive(x: int): int
  requires x > 0
{ x }

function WellFormedness(n: int): int
  ensures var r := WellFormedness(n); Positive(r) > 0  // error: precondition of Positive
{ 1 }

function LetInLambda(n: int): int
  ensures (x => var y := x; LetInLambda(n))(0) == 0
  ensures false  // error
{ 0 }

function WellFormednessInLambda(n: int): int
  ensures (x => var r := WellFormednessInLambda(n); Positive(r))(0) > 0  // error: precondition of Positive
{ 1 }

trait T {
  function Override(n: int): int
    ensures var t: T := this; t.Override(n) == 0
}

class C extends T {
  function Override(n: int): int { 1 }  // error: postcondition of T.Override
}

// The following must verify: the CanCall of a :| constraint is still assumed for calls with other arguments, while
// checking well-formedness, and with its $IsA# facts, and a lambda in the constraint denotes the same handle as in the
// constraint's axiom.

function SuchThatOther(n: nat): nat
  decreases n
  ensures n > 5 ==> var x: nat :| x == SuchThatOther(5); x == 5
{ n }

predicate Five(x: int) { x == 5 }

function NeedsFive(y: int): int
  requires y == 5
{ y }

method SuchThatWellFormedness() {
  assert Five(5);
  var z := NeedsFive(var x :| Five(x); x);
}

datatype AB = A | B

function Opaque(n: int): AB

predicate SuchThatIsA(n: int)
  ensures var e: AB :| e == Opaque(n); e == A || e == B
{ true }

function SuchThatLambda(n: int): int
  ensures var h: int --> int :| h == (x requires SuchThatLambda(n) == 0 => x); h == (x requires SuchThatLambda(n) == 0 => x)
{ 1 }
