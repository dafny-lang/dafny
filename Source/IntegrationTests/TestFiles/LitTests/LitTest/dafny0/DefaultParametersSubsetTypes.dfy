// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// The default value of b must be instantiated with the call's T := Pos, not with T := int.

type Pos = x: int | x > 0 witness 1
type False = b: bool | !b witness false
type Full<!T(!new)> = s: iset<T> | forall y: T :: y in s witness *

predicate IsPos(y: int) { y > 0 }

ghost function F<T(!new)>(s: Full<T>, b: False := exists y: T :: y !in s): bool
  ensures !F(s, b)
{
  b
}

method M() {
  ghost var si: iset<int> := iset y: int | IsPos(y);
  ghost var s: Full<Pos> := si;
  ghost var r := F(s);
  assert 0 !in si;
  assert false; // error
}
