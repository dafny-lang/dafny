// RUN: %exits-with 2 %verify "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

trait Trait {
  const second: int := Second()
  function Second(): int
}

codatatype Stream extends Trait = Cons(head: int, tail: Stream) {
  const third: int := tail.tail.head
  function Second(): int { tail.head }
}

ghost function {:abstemious} BadConst(s: Stream): Stream
{
  Cons(s.third, s)  // error: s.third destructs s more than once
}

ghost function {:abstemious} BadTraitConst(s: Stream): Stream
{
  Cons(s.second, s)  // error: s.second destructs s more than once
}
