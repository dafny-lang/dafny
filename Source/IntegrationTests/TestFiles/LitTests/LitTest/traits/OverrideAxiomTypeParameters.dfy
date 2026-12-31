// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// A nullary constructor is a value of D<X> for every X, so the override axiom must not relate J.F to D<X>.F
// unless X is determined by the type arguments of J.

type One = x: int | x == 0
ghost predicate Ne<X>(a: X, b: X) { a != b }

trait J { ghost function F(): bool }
datatype D<X(!new)> extends J = A {
  ghost function F(): bool { exists a: X, b: X :: Ne(a, b) }
}

method M(u: D<One>, v: D<bool>) requires u == A && v == A {
  assert !u.F();
  assert v.F() by { assert Ne(true, false); }
  var ju: J := u;
  var jv: J := v;
  assert ju.F() != jv.F(); // error: ju and jv are the same value
}

trait L<X> { ghost function F(): bool }
datatype G<X> extends L<X> = B {
  ghost function F(): bool { true }
}

method N(g: G<int>) {
  var l: L<int> := g;
  assert l.F(); // still provable, since X is determined by L<X>
}
