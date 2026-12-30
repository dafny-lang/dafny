// RUN: %testDafnyForEachResolver "%s" -- --default-function-opacity autoRevealDependencies

// B resolves its copies of the reveal statements that autoRevealDependencies adds to A's functions.
module A {
  function F(): int { G() + C.H() }
  function G(): int { 0 }
  class C {
    static function H(): int { 0 }
  }
}

module B refines A {}
