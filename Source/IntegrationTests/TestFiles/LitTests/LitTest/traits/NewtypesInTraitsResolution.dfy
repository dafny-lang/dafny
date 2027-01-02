// RUN: %exits-with 2 %verify --type-system-refresh --general-traits=full "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// A newtype can inherit an override from its base type, but only if it meets the contract also for a "this" of the new type

trait T {
  predicate P() { this is N }
  lemma Any(x: int) requires x > 0 ensures x != 0 decreases x
  lemma Requires() requires P()
  lemma Ensures() ensures this is N
  lemma Decreases() decreases this
  function Reads(): int reads if P() then {} else {}
}
trait Child extends T { lemma Ensures() ensures this is N }

newtype N extends Child = int {
  lemma Any(x: int) { }
  lemma Requires() { }
  lemma Ensures() { }
  lemma Decreases() decreases this { }
  function Reads(): int { 0 }
}

newtype NoTrait = n: N | 0 <= n
newtype Direct extends Child = n: N | 0 <= n // error (x4): inherits four members whose contract depends on "this"
newtype Indirect extends T = n: NoTrait | n < 9 // error (x4)

trait Q { lemma L(x: int) requires x > 0 ensures x != 0 decreases x }
newtype Base extends Q = int { lemma L(x: int) { } }
newtype Fine extends Q = b: Base | 0 <= b

trait Other { }
newtype AlsoFine extends Other = n: N | 0 <= n // the inherited members do not override those of Other
