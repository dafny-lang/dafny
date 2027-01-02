// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

module A {
  class E {
    var x: int
    ghost var Repr: set<object?>

    ghost predicate Valid()
      requires x > 0
      reads this
    {
      true
    }
  }

  class {:autocontracts} Inherited {
    ghost predicate Valid() // error (x2, in B): precondition of e.Valid(), and the postcondition
      ensures Valid() <==> this in Repr && null !in Repr
    {
      true
    }
  }
}

module B refines A {
  class Inherited ... {
    var e: E?
  }
}

class {:autocontracts} Generated { // error: precondition of e.Valid(), called by the generated Valid()
  var e: A.E?
}
