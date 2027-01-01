// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// A body-less Valid() in a trait is overridden by C, so {:autocontracts} must not give it a body too
trait {:autocontracts} T extends object {
  ghost predicate Valid()
}

class C extends T {
  constructor () ensures Repr == {this, null} { Repr := {this, null}; }
  ghost predicate Valid() reads this, Repr ensures Valid() ==> this in Repr { this in Repr && null in Repr }
}

method Test() {
  var c := new C();
  assert c.Valid();
  var t: T := c;
  assert t.Valid();
  assert false; // error
}
