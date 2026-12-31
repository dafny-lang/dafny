// RUN: %testDafnyForEachResolver "%s" -- --warn-redundant-reveals --allow-warnings

opaque function F(x: int): int { x + 1 }
function H(x: int): int { x }
opaque const K := 3
const N := 4

lemma NoEffect() {
  reveal H();
  reveal H, F, K;
  reveal N;
}

function InFunction(x: int): int {
  reveal H; H(x)
}

const InConstant := (reveal H; 1)

method InMatch(x: int) {
  match x {
    case _ => reveal H;
  }
}

function ByMethod(x: int): int
  requires (reveal H; true)
{
  x
} by method {
  reveal H;
  return x;
}

function {:autoReq} AutoReq(x: int): int {
  HiddenInRequires(x)
}

function HiddenInRequires(x: int): int
  requires (hide *; reveal *; H(x) == x)
{
  x
}

abstract module Refined {
  function G(): int { 1 }

  method M() {
    reveal G;
  }
}

module Refining refines Refined {
}

method Hidden() {
  hide *;
  reveal H;
  assert H(1) == 1;
}

method Labels(x: int)
  requires R: x > 0
{
  assert A: x + 1 > x;
  reveal A, R, H;
}

method Wildcard() {
  reveal *;
}

method {:myattr (reveal H; 1)} InAttribute() {
}
