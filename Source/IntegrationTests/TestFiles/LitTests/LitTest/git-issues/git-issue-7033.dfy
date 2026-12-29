// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"

// An iterator must not promise to be Valid() after it has finished: the caller could call MoveNext again.

class C { var x: int  ghost var it: object? }

iterator Inc(c: C)
  modifies c
  ensures c.x == old(c.x) + 1
  ensures Valid() // error
{
  c.x := c.x + 1;
}

method Main() {
  var c := new C;
  c.x := 0;
  var it := new Inc(c);
  var more := it.MoveNext();
  if !more {
    more := it.MoveNext();
    if !more {
      assert c.x == 2; // the compiled program has c.x == 1
    }
  }
}

// Other ways to say it

iterator Unchanged() yields (y: int) ensures unchanged(this) { yield 1; } // error

iterator Alias(c: C) modifies c ensures c.it == this && (c.it is Alias?) && (c.it as Alias?).Valid() { // error
  c.it := this;
}

ghost opaque predicate IsValid(it: ByPredicate?, n: nat) requires it != null reads it, it._reads, it._new {
  if n == 0 then it.Valid() else IsValid(it, n - 1)
}
iterator ByPredicate() ensures IsValid(this, 0) { reveal IsValid(); } // error

twostate predicate Same(o: object) reads o { unchanged(o) }
iterator ByTwoState() ensures Same(this) { } // error

ghost function {:axiom} AlwaysValidOf(it: BySequence?): (f: int ~> bool) requires it != null
  ensures f == ((i: int) reads it, it._reads, it._new => it.Valid())
iterator BySequence() ensures seq(1, AlwaysValidOf(this)) == [true] { } // error

ghost function {:axiom} ValidityOf(it: ByApplication?): (f: int ~> bool) requires it != null
  ensures f == ((i: int) reads it, it._reads, it._new => it.Valid())
iterator ByApplication() ensures ValidityOf(this)(0) { } // error

// Nor may it promise the opposite, and the end of the body is not vacuous

iterator NotValid() ensures !Valid() { } // error

iterator Vacuous() yields (y: int) ensures false { yield 1; } // error

// These clauses don't depend on whether the iterator has finished

iterator WasValid() ensures old(Valid()) ensures Valid() || !Valid() { }

iterator Fields(n: nat) yields (y: int)
  requires n == 3
  ensures n == 3 && ys == old(ys) && _new == old(_new) && unchanged(this`ys)
{
  yield 2;
}

// This clause might depend on it, but holds anyway
ghost opaque predicate Positive(c: C) reads c { c.x > 0 }
iterator Framed(c: C) yield requires Positive(c) ensures Positive(c) && (() => true)() { }

// The verifier can't tell that n.Repr doesn't contain the iterator
class Node {
  var next: Node?
  ghost var Repr: set<object>
  opaque ghost predicate Valid() reads this, Repr {
    this in Repr && (next != null ==> next in Repr && next.Repr <= Repr && this !in next.Repr && next.Valid())
  }
}

ghost predicate {:axiom} Abstract(n: nat)

iterator Linked(n: Node) yields (y: int)
  requires n.Valid() && Abstract(3)
  yield requires n.Valid()
  ensures n.Valid() && Abstract(3) && seq(2, i => i) == [0, 1]
{
  yield 1;
}
