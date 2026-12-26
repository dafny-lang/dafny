// RUN: %testDafnyForEachResolver --expect-exit-code=2 "%s"

// The proofs in the values of these constants contain statements that are not allowed in a proof.

const False: nat := assert false by { expect false; } -1
method {:extern} {:axiom} External() ensures false
const AlsoFalse: nat := assert false by { External(); } -1

class Cell { var x: int  ghost var g: int  constructor() { } }

method Compiled() returns (r: int) { r := 1; }
ghost method Modify(c: Cell) modifies c { c.g := 1; }

const AggregateHeapUpdate: int := assert true by { forall c: Cell | c.g == 7 { c.g := 3; } } 3
const Print: int := assert true by { print 3; } 3
const Expect: int := assert true by { expect true; } 3
const New: int := assert true by { var o := new object; } 3
const CompiledCall: int := assert true by { var y := Compiled(); } 3
const InCalc: int := calc { 1; { print 3; } 1; } 3
const InLambda: int -> int := x => assert true by { print 3; } 3
const Nested: int := var y := (assert true by { print 3; } 3); y
ghost const GhostConstant: int := assert true by { print 3; } 3

class Heap {
  const c: Cell?
  const HeapUpdate: int := assert true by { if c != null { c.x := 3; } } 3
  const GhostHeapUpdate: int := assert true by { if c != null { c.g := 3; } } 3
  const ModifyingCall: int := assert true by { if c != null { Modify(c); } } 3
  const ModifyingLoop: int :=
    assert true by { if c != null { var i := 0; while i < 3 modifies c decreases 3 - i { i := i + 1; } } } 3
}
class Class {
  const Instance: int := assert true by { print 3; } 3
  static const Static: int := assert true by { print 3; } 3
}
trait Trait { const InTrait: int := assert true by { print 3; } 3 }
datatype Datatype = Datatype { const InDatatype: int := assert true by { print 3; } 3 }
newtype Newtype = int { const InNewtype: int := assert true by { print 3; } 3 }

// ----- other expressions outside of bodies, which were checked before

function DefaultValue(x: int := assert true by { print 3; } 3): int { x }
datatype DefaultField = DefaultField(x: int := assert true by { print 3; } 3)
type Constraint = x: int | assert true by { print 3; } x == 0
type Witness = x: int | x == 3 witness assert true by { print 3; } 3
newtype NewtypeConstraint = x: int | assert true by { print 3; } x == 0
newtype NewtypeWitness = x: int | x == 3 ghost witness assert true by { print 3; } 3
