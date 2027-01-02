// RUN: %testDafnyForEachResolver --expect-exit-code=2 "%s" -- --general-traits=full

type Empty = x: int | false witness *
type NoEq = x: int -> int | true witness x => x

trait T0<X(0)> {
  method Default() returns (x: X) { x := *; }
}

trait T00<X(00)> {
}

trait TEq<X(==)> {
}

trait TNoRef<X(!new)> {
}

datatype D0 extends T0<Empty> = D0 // error: auto-init
datatype D0Param<X> extends T0<X> = D0Param // error: auto-init
datatype D00 extends T00<Empty> = D00 // error: nonempty
datatype DNoRef extends TNoRef<object> = DNoRef // error: no references
datatype DEq extends TEq<NoEq> = DEq // error: equality

codatatype C0 extends T0<Empty> = C0 // error: auto-init

newtype N0 extends T0<Empty> = int // error: auto-init
newtype N0Param<X> extends T0<X> = int // error: auto-init
newtype NEq<U> extends TEq<U> = int // error: equality

type A0 extends T0<Empty> // error: auto-init
type A0Param<X> extends T0<X> // error: auto-init
type AEq<U> extends TEq<U> // error: equality

datatype ValidDatatype extends T0<int> = ValidDatatype
codatatype ValidCodatatype extends T0<int> = ValidCodatatype
newtype ValidNewtype extends T0<int> = int
type ValidAbstract extends T0<int>
datatype ValidEqDatatype<U> extends TEq<U> = ValidEqDatatype
