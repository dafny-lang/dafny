// RUN: %build -t:lib --no-verify "%s" --output "%t.doo" > "%t"
// RUN: %resolve "%t.doo" >> "%t"
// RUN: %diff "%s.expect" "%t"

abstract module A {
  function F(x: int): int
  predicate P(x: int)
  least predicate L(x: int)
  greatest predicate G(x: int)
  twostate function T(x: int): int
  twostate predicate Q(x: int)
}

module B refines A {
  function F ... { x }
  predicate P ... { true }
  least predicate L ... { true }
  greatest predicate G ... { true }
  twostate function T ... { x }
  twostate predicate Q ... { true }
}
