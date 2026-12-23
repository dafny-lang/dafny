// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"

// Each function marked "error" has a postcondition, its own or its trait's, claiming that the precondition of a lambda
// holds, which it does not. That precondition calls the function with its own arguments, so proving it while assuming
// the call's CanCall would get the postconditions being proved for free.

function Lambda(n: int): int
  ensures ((x: int) requires Lambda(n) == 0 => x).requires(0)  // error
{ 1 }

function SameValue(n: int): int
  ensures ((x: int) requires x == n && SameValue(x) == 0 => x).requires(n)  // error
{ 1 }

function SuchThat(n: int): int
  ensures var h: int --> int :| h == ((x: int) requires SuchThat(n) == 0 => x); h.requires(0)  // error
{ 1 }

function LetBody(n: int): int
  ensures ((x: int) requires var y := 0; LetBody(n) == y => x).requires(0)  // error
{ 1 }

// The class comes first, so that the axiom of the :| in OverrideSuchThat is generated while translating the override.
class C extends T {
  function Override(n: int): int { 1 }  // error: postcondition of T.Override
  function OverrideSuchThat(n: int): int { 1 }  // error: postcondition of T.OverrideSuchThat
}

trait T {
  function Override(n: int): int
    ensures var t: T := this; ((x: int) requires t.Override(n) == 0 => x).requires(0)
  function OverrideSuchThat(n: int): int
    ensures var t: T := this; var h: int --> int :| h == ((x: int) requires t.OverrideSuchThat(n) == 0 => x); h.requires(0)
}

// The following must verify: the precondition of a lambda still assumes the CanCalls of calls with other arguments, in
// a function's body as in its specification, here behind a condition on the lambda's own parameter.

function Body(n: nat): nat
  ensures Body(n) >= n
{
  if n == 0 then 0 else
    var g := (i: nat) requires i < n && Body(n - 1) >= i => i + 1;
    g(n - 1)
}

function Spec(n: nat): nat
  ensures Spec(n) > 0
  ensures n > 0 ==> ((i: nat) requires i == 0 || Spec(n - 1) > 0 => i).requires(1)
{ n + 1 }
