// RUN: %testDafnyForEachResolver "%s" -- --warn-redundant-reveals --default-function-opacity opaque --allow-warnings

function H(x: int): int { x }
function {:transparent} T(x: int): int { x }

lemma ImplicitlyOpaque() {
  reveal H, T;
}
