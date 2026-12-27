// RUN: %testDafnyForEachResolver --expect-exit-code=2 "%s"

type S = x: int | x < 0 < x ghost witness W() // error
ghost function W(): int ensures W() < 0 < W() { NonEmpty<S>(); 0 }
lemma NonEmpty<X(00)>() ensures exists x: X :: Id(x) == x { var x: X :| true; assert Id(x) == x; }
function Id<X>(x: X): X { x }

type T = x: int | P(x) witness * // error
ghost predicate P(x: int) { IsEmpty(Option<(T, int)>.None) } // the type argument of IsEmpty is inferred
ghost predicate IsEmpty<X(!new)>(o: Option<X>) { !exists x: X :: Id(x) == x }
datatype Option<X> = None | Some(X)
