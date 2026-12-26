// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"

class ChangedInBlock {
  var f: int

  constructor ()
    ensures f == 1 // error: f is 2
  {
    f := 1;
    opaque {
      f := 2;
    }
  }
}

class ChangedInNestedBlock {
  var f: int

  constructor ()
    ensures f == 1 // error: f can be anything
  {
    f := 1;
    opaque {
      opaque {
        f :| assume {:axiom} true;
      }
    }
  }
}

class NotChanged {
  var f: int

  constructor (other: NotChanged)
    modifies other
    ensures f == 1
  {
    f := 1;
    opaque
      modifies other
    {
      other.f := 2;
    }
  }
}

class KeepsType {
  var f: nat
  var g: nat

  constructor (b: bool) {
    f := 1;
    opaque {
      f := 2;
    }
    g := if b then f else 0;
  }
}
