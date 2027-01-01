// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// Inherited code is re-verified if the refining module adds something that may affect it.

module Library {
  export
    reveals Cell, Outcome, Outcome.IsFailure, Outcome.PropagateFailure
    provides Cell.data, Set, Weight, GetWeight, Weigh, NeedsUnchanged

  class Cell {
    var data: int
  }

  method Set(d: Cell)
    modifies d
  {
    d.data := 7;
  }

  datatype Outcome = Pass | Fail {
    predicate IsFailure() { Fail? }
    function PropagateFailure(): Outcome { this }
  }

  ghost function Weight(o: object): int
    reads o

  lemma GetWeight(o: object) returns (w: int)
    ensures w == Weight(o)
  {
    w := Weight(o);
  }

  type Scale = object ~> int // not exported, so A and B cannot see that it is a function type

  ghost const scale: Scale := Weight

  ghost function Weigh(o: object): int
    reads o
  {
    scale(o)
  }

  twostate lemma NeedsUnchanged(o: object)
    requires unchanged(o)
  { }
}

abstract module Shape {
  type T(0)
  class {:autocontracts} Box { var t: T  constructor {:autocontracts false} () { } }
}

module Boxes refines Shape { // {:autocontracts} adds "t != null ==> t in Repr" to Valid()
  import Library
  type T = Library.Cell?
}

abstract module A {
  import opened Library
  import S : Shape

  class C {
    var f: int
  }

  // What the refining module adds

  class NewField { constructor () { new; } } // error: the field that the refining module adds is not initialized
  trait Parent extends object { }
  class NewTraitField extends Parent { constructor () { new; } } // error: the same, for a field of the trait

  method Assign(d: Cell)
    modifies d
    ensures d.data == old(d.data) // error
  { }

  method AssignSuchThat(c: C)
    modifies c
    ensures c.f == old(c.f) // error
  { }

  method AssignLemmaResult(c: C)
    modifies c
    ensures c.f == old(c.f) // error
  { }

  method Allocate()
    requires forall c: C :: c.f == 0
    ensures forall c: C :: c.f == 0 // error
  { }

  method Call(d: Cell)
    modifies d
    ensures d.data == old(d.data) // error
  { }

  method Modify(d: Cell)
    modifies d
    ensures d.data == old(d.data) // error
  { }

  method OpaqueWithoutBody(d: Cell)
    modifies d
    ensures d.data == old(d.data) // error
  { }

  least lemma LoopWithoutBody() { // verified as its prefix lemma
    var x :| x == 5;
    assert x == 5; // error
  }

  method ForWithoutBody() returns (r: int)
    ensures r == 5 // error
  {
    { r := 5; }
  }

  method ReturnFailure() returns (o: Outcome)
    ensures o == Pass // error
  {
    o := Pass;
  }

  type Content

  class {:autocontracts} Container {
    var content: Content
    constructor (c: Content) ensures content == c { content := c; } // error: the generated postcondition "fresh(Repr)"
  }

  class {:autocontracts} Copied {
    var content: Content
    constructor (c: Content) ensures content == c { content := c; } // error: the same
    method Set(c: Content) ensures content == c { content := c; } // error: the generated postcondition "Valid()", which now says "content in Repr"
  }

  ghost predicate IsValid(c: Copied) reads c, c.Repr ensures c in c.Repr && null !in c.Repr ==> IsValid(c) { c.Valid() } // error, since Valid() now says "content in Repr"

  iterator ValidInIterator(c: Copied) reads c, c.Repr ensures c in c.Repr && null !in c.Repr ==> var valid := c.Valid; valid() { } // error: the same, through a function value
  iterator ValidInYield(c: Copied) reads c, c.Repr yield ensures c in c.Repr && null !in c.Repr ==> c.Valid() { yield; } // error: the same

  class {:autocontracts} Refined { constructor () { } }
  ghost predicate IsRefinedValid(r: Refined) reads r, r.Repr ensures r in r.Repr && null !in r.Repr ==> IsRefinedValid(r) { r.Valid() } // error
  lemma ValidOfImport(b: S.Box) ensures b in b.Repr && null !in b.Repr ==> b.Valid() { } // error, since Boxes strengthens Valid()

  // What may depend on an added field

  method FunctionValue(c: C)
    modifies c
  {
    calc { Weigh(c); old(Weigh(c)); } // error (a calc step is checked by other code than an "assert")
  }

  method Precondition(c: C)
    modifies c
  {
    NeedsUnchanged(c); // error
  }

  // This depends on "g" only through the postcondition of GetWeight.
  method Postcondition(c: C) returns (ghost v: int, ghost w: int)
    modifies c
    ensures v == w // error
  {
    { v := GetWeight(c); }
    w := GetWeight(c);
  }

  // The rest does not depend on what the refining module adds.

  ghost function G(n: nat): int

  ghost function Sum(c: C, h: int -> int, n: nat): int
    reads c
  {
    if n == 0 then c.f else h(G(n)) + Sum(c, h, n - 1)
  }

  method Unaffected(c: C, d: Cell, h: int -> int, n: nat)
    modifies c, d
    ensures Sum(c, h, n) == old(Sum(c, h, n)) // would fail if re-verified, since it needs induction
  {
    var x: nat :| x == n;
    var a := new int[x];
  }
}

module B refines A { // an inner "{ }" stands for the inner block in A
  import S = Boxes
  class C ... {
    ghost var f: int // redeclared as ghost, so that this module can assign to it
    ghost var g: int
  }

  class NewField ... { var cell: Cell }
  trait Parent ... { var cell: Cell }

  method Assign... { d.data := 7; }
  method AssignSuchThat... { c.f :| assume {:axiom} c.f == 7; }
  method AssignLemmaResult... { c.f := GetWeight(c); }
  method Allocate... { var c := new C; }
  method Call... { Set(d); }
  method Modify... { modify d; }
  method OpaqueWithoutBody... { opaque modifies d }
  least lemma LoopWithoutBody... { var x := 5; while x > 5 }
  method ForWithoutBody... { { } for i := 0 to 3 invariant r >= 0 }
  method ReturnFailure... { :- Fail; }

  type Content = Cell // so {:autocontracts} adds "Repr := Repr + {content};" to the inherited constructors
  class Container ... { } // refined here, unlike Copied
  class Refined ... { var cell: Cell?  ghost predicate Valid...  constructor... { cell := null; } } // so Valid() also says "cell != null ==> cell in Repr"

  method FunctionValue... { c.g := 7; }
  method Precondition... { c.g := 7; }
  method Postcondition... { { } c.g := 7; }
  method Unaffected... { var x := n; ghost var w; w := GetWeight(c); c.g := w; d.data := 7; }
}
