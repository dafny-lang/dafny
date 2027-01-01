// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

class D {
  constructor () { }
}

class {:autocontracts} WrongElement {
  ghost var Repr: set<WrongElement>
  var d: D
  ghost predicate Valid() { true }
  constructor () { // error: d is not a WrongElement
    d := new D();
  }
}

class HasNull {
  ghost var Repr: set<object?>
  constructor ()
    ensures null in Repr
  {
    Repr := {null};
  }
}

class {:autocontracts} NonNullElement {
  ghost var Repr: set<object>
  var h: HasNull
  ghost predicate Valid() { true }
  constructor () { // error: h.Repr contains null
    h := new HasNull();
  }
}

class {:autocontracts} Good {
  ghost var Repr: set<object>
  var d: D
  ghost predicate Valid() { true }
  constructor () {
    d := new D();
  }
  method Set() {
    d := new D();
  }
}
