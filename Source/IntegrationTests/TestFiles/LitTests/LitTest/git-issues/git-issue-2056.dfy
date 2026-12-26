// RUN: %exits-with 4 %build --allow-deprecation --allow-warnings "%s" > "%t"
// RUN: %exits-with 4 %build --allow-deprecation --allow-warnings --type-system-refresh=false --general-newtypes=false --general-traits=legacy "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"

// A refining module may add statements that change state that the inherited code depends on. Then the inherited code
// is checked again. Before, its assertions and postconditions were assumed.
// The test uses "build", since "verify" skips refining iterators (issue 6787).

module T {
  class Box<A> {
    var a: A
    constructor (a: A) ensures this.a == a { this.a := a; }
  }
}

abstract module X {
  import opened T
  method M() returns (x: int) ensures x == 1 {
    var a := 1;
    var b' := new Box(1);
    assert b'.a == 1;
    return b'.a;  // error: inherited postcondition, checked again
  }
}

module Y refines X {
  method M ... {
    ...;
    assert ...;
    b'.a := 0;
    ...;
  }
}

module Library {
  class Cell {
    var data: int
    constructor () {}
  }

  ghost function Weight(o: object): int
    reads o

  lemma IsWeightless(o: object) returns (b: bool)
    ensures b <==> Weight(o) == 0
  {
    b := Weight(o) == 0;
  }

  lemma Handle(o: object) returns (h: object ~> int)
    ensures h.requires(o)
  {
    h := (x: object) reads x => Weight(x);
  }

  lemma Counter(o: object) returns (h: int ~> int)
    ensures forall i :: h.requires(i)
  {
    h := (i: int) reads o => Weight(o);
  }

  lemma Need(o: object)
    requires Weight(o) == 0
  {
  }
}

abstract module A {
  import opened Library

  class C {
    var f: int
    constructor () {}
  }

  ghost function F(c: C): int
    reads c

  ghost function Indirect(c: C): int
    reads c
  {
    F(c)
  }

  ghost function Own(c: C): int
    reads c
  {
    c.f
  }

  method Modify(c: C) modifies c {
    var n := c.f;
    assert true;
    assert n == c.f;  // error: inherited assertion, checked again
  }

  method NestedModify(c: C, b: bool) modifies c {
    var n := c.f;
    if b {
    }
    assert n == c.f;  // error
  }

  method LoopModify(c: C) modifies c {
    var n := c.f;
    assert true;
    assert n == c.f;  // error
  }

  method OpaqueModify(c: C) modifies c {
    var n := c.f;
    assert true;
    assert n == c.f;  // error
  }

  method MergedModify(c: C, d: C) modifies c, d requires c != d {
    var n := c.f;
    modify d;
    assert n == c.f;  // error
  }

  method WhileHeap(c: C) modifies c {
    var n := c.f;
    assert true;
    assert n == c.f;  // error
  }

  method WhileLocal() {
    var n := 5;
    assert true;
    assert n == 5;  // error
  }

  method ForOutParameter() returns (r: int)
    ensures r == 5
  {
    r := 5;
  }

  method MergedLoop() {
    var i, k := 0, 3;
    while i < 10
      invariant i <= 10
      decreases 10 - i
    assert k == 3;  // error
  }

  method AddedField(c: C) modifies c requires F(c) == 0 {
    assert true;
    assert F(c) == 0;  // error
  }

  method AddedFieldSuchThat(c: C) modifies c requires F(c) == 0 {
    assert true;
    assert F(c) == 0;  // error
  }

  method AddedFieldLemma(c: C) modifies c requires F(c) == 0 {
    assert true;
    assert F(c) == 0;  // error
  }

  method AddedFieldForall(c: C) modifies c requires F(c) == 0 {
    assert true;
    assert F(c) == 0;  // error
  }

  method AddedFieldIndirect(c: C) modifies c requires Indirect(c) == 0 {
    assert true;
    assert Indirect(c) == 0;  // error
  }

  method AddedFieldPrecondition(c: C) modifies c {
    ghost var weightless := IsWeightless(c);
    assert true;
    if weightless {
      Need(c);  // error
    }
  }

  method AddedFieldUnchanged(c: C) modifies c {
    assert true;
    assert unchanged(c);  // error
  }

  method AddedFieldFunctionValue(c: C, h: C ~> int) modifies c requires h.requires(c) {
    assert true;
    assert h.requires(c);  // error
  }

  method AddedFieldFunctionResult(c: C) modifies c {
    ghost var h := Handle(c);
    ghost var n := h(c);
    assert true;
    assert n == h(c);  // error
  }

  method AddedFieldSequence(c: C) modifies c {
    ghost var h := Counter(c);
    assert true;
    ghost var s := seq(3, h);  // error
  }

  method ImportedField(d: Cell) modifies d {
    var n := d.data;
    assert true;
    assert n == d.data;  // error
  }

  method EmptyBody(c: C) modifies c
    ensures c.f == old(c.f)
  {
  }

  iterator EmptyIterator(c: C) yields (x: int)
    modifies c
    ensures c.f == old(c.f)
  {
  }

  iterator AddedFieldIterator(c: C) yields (x: int) modifies c {
    ghost var n := F(c);
    assert true;
    assert n == F(c);  // error
  }

  // Positive controls
  method StillHolds(c: C, d: C) modifies d requires c != d {
    var n, k := c.f, 5;
    assert true;
    assert n == c.f && k == 5;
  }

  method SameEffect(c: C, d: C) modifies d requires c != d {
    var n, i := c.f, 0;
    modify d;
    while i < 10
      invariant i <= 10
      decreases 10 - i
      modifies d
    assert n == c.f && i == 10;
  }

  method Superposition(c: C) modifies c requires Own(c) == 0 {
    assert true;
    assert Own(c) == 0;
  }

  method NoChange(c: C) modifies c {
    var n := c.f;
    assert true;
    assert n == c.f;
  }
}

module B refines A {
  class C ... {
    ghost var g: int
  }

  ghost function F... {
    c.g
  }

  lemma Seven() returns (r: int)
    ensures r == 7
  {
    r := 7;
  }

  method Modify... {
    ...;
    assert ...;
    modify c;
    ...;
  }

  method NestedModify... {
    ...;
    if ... {
      modify c;
    }
    ...;
  }

  method LoopModify... {
    ...;
    assert ...;
    var i := 0;
    while i < 3 {
      modify c;
      i := i + 1;
    }
    ...;
  }

  method OpaqueModify... {
    ...;
    assert ...;
    opaque
      modifies c
    {
      modify c;
    }
    ...;
  }

  method MergedModify... {
    ...;
    modify ... {
      if c.f == 3 {
        modify d;
      }
    }
    modify c;
    ...;
  }

  method WhileHeap... {
    ...;
    assert ...;
    while *
      modifies c
    var next := 0;
    ...;
  }

  method WhileLocal... {
    ...;
    assert ...;
    while n > 0
      invariant n >= 0
    var next := 0;
    ...;
  }

  method ForOutParameter... {
    ...;
    for i := 0 to 3
      invariant r >= 0
  }  // error: inherited postcondition, checked again

  method MergedLoop... {
    ...;
    while ...
      invariant k >= 0
    var next := 0;
    ...;
  }

  method AddedField... {
    assert ...;
    c.g := 3;
    ...;
  }

  method AddedFieldSuchThat... {
    assert ...;
    c.g :| assume c.g > 3;
    ...;
  }

  method AddedFieldLemma... {
    assert ...;
    c.g := Seven();
    ...;
  }

  method AddedFieldForall... {
    assert ...;
    forall x | x == c {
      x.g := 3;
    }
    ...;
  }

  method AddedFieldIndirect... {
    assert ...;
    c.g := 3;
    ...;
  }

  method AddedFieldPrecondition... {
    ...;
    assert ...;
    c.g := 3;
    ...;
  }

  method AddedFieldUnchanged... {
    assert ...;
    c.g := 3;
    ...;
  }

  method AddedFieldFunctionValue... {
    assert ...;
    c.g := 3;
    ...;
  }

  method AddedFieldFunctionResult... {
    ...;
    assert ...;
    c.g := 3;
    ...;
  }

  method AddedFieldSequence... {
    ...;
    assert ...;
    c.g := 3;
    ...;
  }

  method ImportedField... {
    ...;
    assert ...;
    d.data := d.data + 1;
    ...;
  }

  method EmptyBody... {
    modify c;
  }  // error: inherited postcondition, checked again

  iterator EmptyIterator... {
    modify c;
  }  // error: inherited postcondition, checked again

  iterator AddedFieldIterator... {
    ...;
    assert ...;
    c.g := 3;
    ...;
  }

  method StillHolds... {
    ...;
    assert ...;
    modify d;
    d.g := 4;
    while *
      modifies d
    var i := 0;
    while i < 3
      invariant 0 <= i <= 3
    assert i <= 3;
    ...;
  }

  method SameEffect... {
    ...;
    modify ...;
    while ...
    assert ...;
  }

  method Superposition... {
    assert ...;
    c.g := 3;
    ...;
  }

  // None of the added statements can change what the inherited code depends on.
  method NoChange... {
    ...;
    assert ...;
    var i := 0;
    while i < 3 {
      i := i + 1;
      if i == 2 {
        break;
      }
    }
    opaque
      ensures i >= 2
    {
      i := i + 1;
    }
    ghost var j :| j > i;
    var k := Seven();
    forall x: int ensures x * x >= 0 {
    }
    print i;
    expect i > 0;
    ...;
  }
}

module Allocation {
  class C {
    var d: int
    constructor () {}
  }

  method Assertion() {
    assert true;
    assert forall c: C? {:trigger allocated(c)} :: allocated(c) ==> old(allocated(c));
  }

  method AssertionBeforeCall() {
    assert true;
    assert forall c: C? {:trigger allocated(c)} :: allocated(c) ==> old(allocated(c));
  }

  method Postcondition()
    ensures forall c: C? {:trigger allocated(c)} :: allocated(c) ==> old(allocated(c))
  {
    assert true;
  }

  iterator Allocate() yields (x: int) {
    assert true;
    assert _new == {};
  }

  iterator YieldEnsures() yields (x: int)
    yield ensures _new == {}
  {
    assert true;
    yield 3;
  }

  iterator Ensures() yields (x: int)
    ensures _new == {}
  {
    assert true;
  }

  // Positive controls
  method StillHolds(n: nat) returns (r: C?)
    ensures n > 0 ==> r != null
  {
    var i := 0;
    r := null;
    while i < n
      invariant i <= n && (i > 0 ==> r != null)
    {
      r := new C();
      i := i + 1;
    }
    assert true;
  }

  iterator StillHoldsInIterator() yields (x: int)
    yield ensures |xs| == 1
    ensures |xs| == 1
  {
    assert true;
    yield 3;
    assert |xs| == 1;
  }
}

module RefinedAllocation refines Allocation {
  method Assertion ... {
    assert ...;
    var c: C? := new C();
    assert allocated(c);
    ...; // error
    assert false;
  }

  method AssertionBeforeCall ... {
    assert ...;
    var c: C? := Make();
    assert allocated(c);
    ...; // error
    assert false;
  }

  method Make() returns (c: C)
    ensures fresh(c)
  {
    c := new C();
  }

  method Postcondition ... {
    ...;
    var c := new C(); // error
  }

  iterator Allocate ... {
    assert ...;
    var c := new C();
    assert c in _new;
    ...; // error
    assert false;
  }

  iterator YieldEnsures ... {
    assert ...;
    var c := new C();
    ...; // error
  }

  iterator Ensures ... {
    ...;
    var c := new int[3]; // error
    assert c in _new;
  }

  method StillHolds ... {
    ...;
    assert ...;
    var c := new C();
  }

  iterator StillHoldsInIterator ... {
    assert ...;
    var c := new C();
    ...;
  }
}
