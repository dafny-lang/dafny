// RUN: %exits-with 2 %resolve "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

module A {
  class Cell {
    var data: int
  }

  method M(c: Cell)
    modifies c
  {
    modify c { // error: a modify statement cannot have a block statement
      c.data := 1;
    }
  }
}

module B refines A {
  method M... {
    modify ... { // error: a modify statement cannot have a block statement
    }
  }
}
