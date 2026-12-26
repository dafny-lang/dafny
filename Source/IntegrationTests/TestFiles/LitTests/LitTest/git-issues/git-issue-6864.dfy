// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"

class ChangedInBlock {
  var f: int

  constructor ()
    ensures f == 1
  {
    f := 1;
    opaque {
      f := 2;
    }
  } // error: f == 2
}

class ChangedInNestedStatement {
  const c: int
  var f: int

  constructor (b: bool)
    ensures c == 1 // error: c can be 2
    ensures f == 1 // error: f can be 2
  {
    c, f := 1, 1;
    opaque {
      if b {
        opaque {
          c, this.f := 2, 2;
        }
      }
    }
  }
}

class NotChanged {
  var f: int
  var g: int

  constructor ()
    ensures f == 1 && g == 3
  {
    f, g := 1, 1;
    opaque {
      g := 2;
    }
    g := 3;
  }
}

class AfterNew {
  var f: int

  constructor ()
    ensures f == 2
  {
    f := 1;
    new;
    opaque
      modifies this
      ensures f == 2
    {
      f := 2;
    }
  }
}
