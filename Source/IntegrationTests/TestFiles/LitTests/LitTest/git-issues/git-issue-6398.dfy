// RUN: %testDafnyForEachResolver "%s"

// Each lemma needs Empty's definition at the type argument that c is read with, which comes from the
// receiver's type (bool) in OtherInstantiation and from C's parent type (int) in Inherited.

trait T<E> extends object {
  static ghost function Empty(): seq<E> { [] }
  ghost const c: seq<E> := Empty()

  lemma OtherInstantiation(t: T<bool>) ensures t.c == [] { }
}

class C extends T<int> {
  lemma Inherited() ensures c == [] { }
}
