// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// The constraint of a numeric subset type or newtype may call a function. A variable of
// such a type must let the verifier unfold that function, not just know that it holds.

newtype int32 = x | -0x8000_0000 <= x < 0x8000_0000

predicate AtLeast81(x: int32) { 81 <= x }
type Bits = x: int32 | AtLeast81(x) witness *

predicate InRange(x: int32) { 81 <= x <= 4096 }
type BitsToGenerate = x: int32 | InRange(x) witness *

datatype Key = Key(lengthBits: Bits)

method Parameter(b: Bits) {
  assert 81 <= b;
}

method SubsetToSubset(b: BitsToGenerate) returns (k: Key) {
  k := Key(lengthBits := b);
}

predicate Positive(x: int) { 0 < x }
type Pos = x: int | Positive(x) witness *

method IntBased(p: Pos, q: Pos) returns (r: nat) {
  r := p + q;
}

predicate NonNegative(x: int32) { 0 <= x }
type NonNegLong = x: int32 | NonNegative(x) witness *

function Diff(now: NonNegLong, created: NonNegLong): int32 {
  now - created // no overflow, since both are non-negative
}

method Local() {
  var b: Bits :| true;
  assert 81 <= b;
}

method StillChecked(b: Bits) {
  assert 82 <= b; // error: b may be 81
}
