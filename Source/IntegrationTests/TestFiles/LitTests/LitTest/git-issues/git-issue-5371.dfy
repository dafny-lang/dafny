// RUN: %verify "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// Static members used through their type (T.c), through an instance (t.F()) and unqualified in their type (F() in G)

newtype T = bv1 {
  static const c := 0 as T
  static function F(): int { 7 }
  function G(): int { F() }
}
const c := T.c

method M(t: T) {
  assert c == 0 && t.F() == 7 && t.G() == 7;
}
