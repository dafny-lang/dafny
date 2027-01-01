// RUN: %translate go %trargs "%s" > "%t"
// RUN: %OutputCheck --file-to-check "%S/git-issue-6958-go-split-go/src/git-issue-6958-go-split.go" "%s"
// CHECK: m_M\.Type_small_\(\)

// Dafny compiles M but not M.Small, so uses of M.Small keep its extern name for Go code added to M's package by hand.
module M {
  newtype {:compile false} {:extern "small"} Small = x: int | x < 10 witness 7
}

method Init<X(0)>() {
  var x: X := *;
  print x, "\n";
}

method Main() {
  Init<M.Small>();
}
