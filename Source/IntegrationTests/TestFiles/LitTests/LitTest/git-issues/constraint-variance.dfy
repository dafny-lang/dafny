// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

predicate P<X>(x: X) { true }

type Covariant<+X(!new)> = b: bool | b == !exists x: X :: P(x) witness * // error: constraint does not respect variance
newtype CovariantNewtype<*X(!new)> = b: bool | (forall x: X :: P(x) ==> b) witness * // error: constraint does not respect variance
type Contravariant<-X(!new)> = b: bool | b ==> exists x: X :: P(x) witness * // error: constraint does not respect variance

type Nonvariant<X(!new)> = b: bool | b == !exists x: X :: P(x) witness *
type NonEmpty<+X> = s: seq<X> | |s| > 0 witness *
type Two<+X(!new), -Y(!new)> = b: bool | b ==> (exists x: X :: P(x)) && !exists y: Y :: P(y) witness *
