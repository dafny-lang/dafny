// Correct refinements, for ../git-issue-6786-types.dfy. The types are omitted, repeated, spelled in another way, or
// replace the abstract types of the refined module.
abstract module I {
  type V(0)
}
module J refines I {
  type V = int
}
module K {
  type W = int
}
abstract module A {
  import X : I
  import K
  type T(==, 0)
  type U(0)
  type Elem(0)
  type Pair<X> = (X, nat)
  datatype D<X> = Nil | Cons(x: X, d: D<X>)
  newtype Small = x: int | 0 <= x < 10
  class C<X> { }
  module N { datatype E = E(e: int) }
  method Omitted() returns (r: int)
    ensures r >= 0
  {
    var x: nat :| true;
    r := x;
  }
  method Repeated() returns (r: int)
    ensures r >= 0
  {
    var x: nat, y: int := *, *;
    r := x;
  }
  method Synonym() returns (r: nat) {
    var p: Pair<int> := *;
    r := p.1;
  }
  method Abstract() {
    var a: T := *;
    var b: seq<U> := *;
    var d: D<Elem> := *;
    var s: Small := *;
    var e: N.E := *;
  }
  method Imported() {
    var v: X.V := *;
    var w: K.W := *;
  }
  method Inferred(t: T) {
    var a :| a == t;
    var n :| n == 3;
  }
  method Generic<G(0)>(g: G, c: C<G>) {
    var h: G := *;
    var k: C<G> := *;
    var m: C?<G> := *;
    var f: G -> bool := *;
  }
}

module B refines A {
  import X = J
  type T = int
  datatype U = U1 | U2
  type Elem = nat
  method Omitted() returns (r: int) {
    var x := 5;
  }
  method Repeated() returns (r: int) {
    var x: nat, y: int := 1, -1;
  }
  method Synonym() returns (r: nat) {
    var p: (int, nat) := (-1, 2);
  }
  method Abstract() {
    var a: int := 3;
    var b: seq<U> := [U1];
    var d: D<nat> := Cons(4, Nil);
    var s: Small := 5;
    var e: N.E := N.E(6);
  }
  method Imported() {
    var v: X.V := 7;
    var w: int := 8;
  }
  method Inferred(t: T) {
    var a := t;
    var n := 3;
  }
  method Generic<G(0)>(g: G, c: C<G>) {
    var h: G := g;
    var k: C<G> := c;
    var m: C?<G> := null;
    var f := (x: G) => true;
  }
}

module B2 refines B { }

method Main() {
  var o := B2.Omitted();
  var r := B.Repeated();
  var s := B.Synonym();
  print o, " ", r, " ", s, "\n";
}
