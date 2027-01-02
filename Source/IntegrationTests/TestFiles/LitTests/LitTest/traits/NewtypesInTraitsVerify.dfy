// RUN: %exits-with 4 %verify --type-system-refresh --general-traits=full "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// https://github.com/dafny-lang/dafny/issues/6973: a type test did not tell apart two newtypes with the same base type
module TypeTest {
  trait T { function F(): int ensures !(this is N2) ==> F() == 1 }
  newtype N extends T = int { function F(): int { 0 } } // error: N is not N2
  newtype N2 extends T = int { function F(): int { 0 } }
  type Low = x: N | x < 9 witness *

  method Test(n: N, n2: N2, t: T, u: T)
    requires n as int == n2 as int && t == n && u == n2
  {
    if
    case true => assert t is N2; // error
    case true => assert t == u; // error
    case true => var x := t as N2; // error
    case true => assert t is N && !(t is N2) && t != u && t as N == n && (t is Low <==> n < 9); assert false; // error
  }
}

// https://github.com/dafny-lang/dafny/issues/6794: two overrides applied to the same trait value
module Dispatch {
  trait T { function F(): int }
  newtype Pos extends T = x: int | 0 < x witness 1 { function F(): int { 1 } }
  newtype Any extends T = int { function F(): int { 2 } }

  lemma False() ensures false { // error
    var a: Any := 5;
    var p: Pos := 5;
    assert a.F() == 2 && p.F() == 1;
  }

  method Constraint(t: T) requires t is Any {
    var a := t as Any;
    var p := a as int as Pos; // error: a may be negative
  }
}

// The kinds of base types, among them a type parameter, whose values are boxes, and a newtype
module BaseTypes {
  trait T<X> { }
  newtype Bool extends T<int> = bool
  newtype Bool' extends T<int> = bool
  newtype Seq<X> extends T<X> = seq<X>
  newtype Seq'<X> extends T<X> = seq<X>
  newtype Wrap<X> extends T<X> = x: X | true witness *
  newtype Wrap'<X> extends T<X> = x: X | true witness *
  newtype Nested extends T<int> = b: Bool | b == b
  newtype Plain = b: Bool | b == b

  method Test<X>(b: Bool, s: Seq<X>, x: X, n: Nested, p: Plain) {
    var t: T<int>, u: T<X>;
    if
    case true => t := b; assert t is Bool && !(t is Bool') && t as Bool == b; assert false; // error
    case true => u := s; assert u is Seq<X> && !(u is Seq'<X>) && u as Seq<X> == s; assert false; // error
    case true => u := x as Wrap<X>; assert u is Wrap<X> && !(u is Wrap'<X>) && (u as Wrap<X>) as X == x; assert false; // error
    case true => t := n; assert t is Nested && !(t is Bool) && t as Nested == n && t != n as Bool; assert false; // error
    case true => t := p as Bool; assert t is Bool && !(t is Nested) && (t as Bool) as Plain == p; assert false; // error
  }
}

// Values are converted to the trait where they are assigned to an element or a field, or compared with one
module Conversions {
  trait T { }
  newtype A extends T = int
  newtype B extends T = int
  class Cell { var t: T  constructor (t: T) { this.t := t; } }

  method Both() returns (a: A, b: B) ensures a == 0 && b == 0 { return 0, 0; }

  method Test(row: array<T>, cell: Cell, a: A, b: B, t: T)
    requires row.Length == 2 && a == 0 && b == 0 && t == a
    modifies row, cell
  {
    if
    case true => row[0], cell.t := Both(); assert row[0] == a && cell.t == b && row[0] != cell.t; assert false; // error
    case true => assert t in {a, b} && t !in {b} && t in multiset{a} && t !in multiset{b}; assert false; // error
    case true => assert t in (iset x: A | true) && t !in (iset x: B | true); assert false; // error
  }
}

// Constraints, fields, functions as values, and out-parameters of type-parameter types
module Representations {
  trait T { }
  newtype Pos extends T = x: int | 0 < x witness 1
  newtype A extends T = int { const k: Pos }
  newtype Small extends T = a: A | (a as T) is A && a < 9 witness 0
  class Cell { var p: Pos  constructor () }

  method Id<X>(x: X) returns (y: X) ensures y == x { return x; }
  opaque ghost predicate Defined(f: A --> int, a: A) { f.requires(a) }
  lemma Apply(f: A --> int, a: A) requires Defined(f, a) ensures (reveal Defined(); f(a)) == 3

  method Test(a: A, cell: Cell, f: A --> int) requires a == 5 && f.requires(a) {
    if
    case true => assert a is Small && a as Small as A == a && 5 is A; assert false; // error
    case true => assert 0 < a.k as int && 0 < cell.p as int; assert false; // error
    case true => var y := f(a); var i := Id(a); assert i == a; assert false; // error
  }

  method TestApply(a: A, f: A --> int) requires Defined(f, a) {
    Apply(f, a);
    assert f.requires(a);
    assert false; // error
  }
}

// In a member that a newtype inherits from the trait, "this" is the trait value
module This {
  trait T {
    predicate IsA() { this is A }
    function OnlyA(): int requires this is A { 1 }
    lemma K() decreases this
    lemma L(k: nat) decreases k, this, 0 { if 0 < k && this is B { (this as B).M(k - 1); } }
  }
  newtype A extends T = int { lemma K() decreases this { } }
  newtype B extends T = int {
    lemma K() decreases this { }
    lemma M(k: nat) decreases k, this, 1 { L(k); }
  }
  newtype SmallB = b: B | b < 9

  method Test(a: A, b: B, s: SmallB) {
    if
    case true => assert s.IsA(); // error
    case true => assert b.IsA(); // error
    case true => var x := b.OnlyA(); // error
    case true => var x := a.OnlyA(); assert a.IsA() && !b.IsA(); assert false; // error
  }
}
