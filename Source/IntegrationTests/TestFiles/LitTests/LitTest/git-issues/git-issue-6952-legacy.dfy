// RUN: %verify --type-system-refresh=false --general-newtypes=false "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// B's copy of the bound variable Some, which the legacy resolver gives the constructor Some, captures nothing
abstract module A {
  datatype D = Some(x: int) | None
  method M(d: D) returns (r: D) ensures r == d {
    match d
    case Some => r := Some;
  }
}

module B refines A { }
