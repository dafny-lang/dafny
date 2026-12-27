// RUN: %testDafnyForEachResolver --expect-exit-code=2 "%s"

module P { type V = int  datatype W = W }
module Q { datatype W = W }
abstract module I { type V(0)  module N { datatype E = E } }
module J refines I { type V = int }

abstract module A {
  import P
  import Q
  import X : I
  module N { module O { datatype E = E } }
  class C<G> { }
  datatype D<G> = D(g: G)
  datatype W = W
  type T(0)
  type U(0)
  type S(0)
  type Pair<G> = (G, nat)

  method Different() {
    var constraint: nat := *;
    var kind: int := *;
    var width: bv2 := *;
    var finiteSet: set<int> := *;
    var finiteMap: map<int, int> := *;
    var nullable: C<int> := *;
    var argument: seq<nat> := *;
    var inferred :| inferred == 3;
    var replaced: T := *;
    var subset: S := *;
    var moduleOf: P.W := *;
    var own: W := *;
    var datatypeArgument: D<nat> := *;
    var first: int, second: nat := *, *;
  }

  method Same<G(0)>(g: G, c: C<G>) {
    var argument: D<T> := *;
    var datatypeForAbstract: U := *;
    var subset: S := *;
    var synonym: Pair<int> := *;
    var expanded: (int, nat) := *;
    var nested: N.O.E := *;
    var imported: P.V := *;
    var bound: X.V := *;
    var boundNested: X.N.E := *;
    var parameter: G := *;
    var nonNull: C<G> := *;
    var arrow: G -> bool := *;
    var inferred :| inferred == 3;
  }
}

module B refines A {
  import X = J
  type T = int
  datatype U = U
  type S = x: int | x == 0

  method Different() { // each of these declarations is an error
    var constraint: int := 1;
    var kind: bv2 := 1;
    var width: bv3 := 1;
    var finiteSet: iset<int> := iset{};
    var finiteMap: imap<int, int> := imap[];
    var nullable: C?<int> := null;
    var argument: seq<int> := [];
    var inferred := 3 as bv2;
    var replaced: nat := 1;
    var subset: int := 0;
    var moduleOf: Q.W := Q.W;
    var own: P.W := P.W;
    var datatypeArgument: D<int> := D(1);
    var first: int, second: int := 1, 1;
  }

  method Same<G(0)>(g: G, c: C<G>) {
    var argument: D<int> := D(1);
    var datatypeForAbstract: U := U;
    var subset: S := 0;
    var synonym: (int, nat) := (1, 1);
    var expanded: Pair<int> := (1, 1);
    var nested: N.O.E := N.O.E;
    var imported: int := 1;
    var bound: X.V := 1;
    var boundNested: X.N.E := X.N.E;
    var parameter: G := g;
    var nonNull: C<G> := c;
    var arrow: G -> bool := _ => true;
    var inferred := 3;
  }
}
