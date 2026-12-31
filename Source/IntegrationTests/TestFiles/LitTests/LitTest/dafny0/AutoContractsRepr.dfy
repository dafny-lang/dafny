// RUN: %exits-with 2 %verify "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

class {:autocontracts} C {
  var Repr: set<object> // error: must be ghost
  ghost predicate Valid() { true }
  constructor () { }
}
