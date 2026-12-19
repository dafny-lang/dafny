// RUN: %testDafnyForEachResolver "%s"

// Each lemma needs Empty's definition at the type argument that c is read with.

trait T<E> extends object {
  static ghost function Empty(): seq<E> { [] }
  ghost const c: seq<E> := Empty()

  // bool, from the receiver's type
  lemma OtherInstantiation(t: T<bool>) ensures t.c == [] { }
}

class G<Y> extends T<seq<Y>> { }

// seq<real>, from G's parent type T<seq<Y>> with Y := real
lemma ViaGeneric(g: G<real>) ensures g.c == [] { }
