// RUN: %build -t:lib --no-verify "%s" --output "%t.doo" > "%t"
// RUN: %resolve --print-mode Serialization --rprint:- "%t.doo" >> "%t"
// RUN: %diff "%s.expect" "%t"

abstract module A {
  newtype N = x: int | 0 <= x
  datatype D = X | Y
}

module B refines A {
  newtype N ... {
    predicate IsZero() { this == 0 }
  }
  datatype D ... {
    predicate IsX() { this.X? }
  }
}
