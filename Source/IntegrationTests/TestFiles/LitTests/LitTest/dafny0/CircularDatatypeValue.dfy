// RUN: %testDafnyForEachResolver --expect-exit-code=2 "%s"

// A type like S<D> may have a value only if D does. So, S<D> does not show that the datatype D has a value.

module Types {
  export Opaque provides Abstract, Synonym
  export Promise reveals S, S0, N
  type Abstract(00)<X(00)>
  type Synonym(00)<X(00)> = S<X>
  type S<X(00)> = s: seq<X> | |s| == 1 ghost witness [var x: X :| true; x]
  newtype N<X(00)> = i: int | i == 0
  type S0<X(0)> = s: seq<X> | |s| <= 1 witness []
}

module FromSubsetType {
  import opened Types`Promise
  datatype D = A(s: S<D>) // error: D may be empty
  lemma Empty(d: D) ensures false { Empty(d.s[0]); }
  lemma False() ensures false { var d: D :| true; Empty(d); }
}

module FromSubsetTypeCompiled {
  import opened Types`Promise
  datatype D = A(s: S0<D>) // error: D may be empty
}

module FromNewtype {
  import opened Types`Promise
  datatype D = A(s: N<D>) // error: D may be empty
}

module FromAbstractType {
  type Abstract(00)<X(00)>
  datatype D = A(s: Abstract<D>) // error: D may be empty
}

module FromOpaqueSynonym {
  import opened Types`Opaque
  datatype D = A(s: Synonym<D>) // error: D may be empty
}

module ThroughOtherDatatypes {
  import opened Types`Promise
  import O = Types`Opaque
  datatype E<X(00)> = E(s: S<X>)
  datatype D = A(e: E<D>) // error: D may be empty
  datatype F<X(00)> = F(s: O.Synonym<X>)
  datatype G = A(f: F<G>) // error: G may be empty
  datatype First = First(s: S<Second>) // error: Second may be empty
  datatype Second = Second(d: First)
}

module GhostTupleComponent {
  datatype D = A(t: (ghost D, int)) // warning: D is empty
  ghost const d: D // error: D may be empty
}

module EmptyFunctionResult {
  datatype D = A(f: int -> D)
  ghost const d: D // error: D may be empty
}
