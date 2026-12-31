// NONUNIFORM: Only C# compiles floating-point types
// RUN: %run "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// Converting NaN to int fails, also through a newtype, so the compiled code checks c.f as int == 3 only after the
// conjunct that rules NaN out.

newtype F = x: fp64 | true

class C {
  const f: F
  constructor (f: F) { this.f := f; }
}

method Main() {
  var nan, three: fp64 := fp64.NaN, 3.0;
  var a := new C(nan as F);
  var b := new C(three as F);
  var s := {a, b};
  print forall c: C, j: int {:nowarn} | c in s && 0 <= j < 3 &&
    (j < 0 || (c.f.IsFinite && (c.f as real).Floor as real == c.f as real)) && c.f as int == 3 :: j < 4, "\n";
}
