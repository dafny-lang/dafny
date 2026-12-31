// RUN: %exits-with 2 %resolve "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

codatatype Stream = Cons(head: int, tail: Stream)

trait T {
  function {:abstemious} f(s: Stream): Stream
}

class C extends T {
  function f(s: Stream): Stream { Cons(0, Cons(1 - s.tail.tail.head, s)) } // error: must be abstemious
}

class D extends T {
  function {:abstemious false} f(s: Stream): Stream { Cons(0, s) } // error: must be abstemious
}

class E extends T {
  function {:abstemious} f(s: Stream): Stream { Cons(0, s) }
}

// g(o) is co-recursive only because T.f is abstemious
function g(o: T): Stream { Cons(1, o.f(g(o))) }
