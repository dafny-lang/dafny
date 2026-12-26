// For ../git-issue-6786-types.dfy: a declaration without a type gets the inherited type, and the value must have that type.
abstract module A {
  method NonNeg() returns (r: int)
    ensures r >= 0
  {
    var x: nat :| true;
    r := x;
  }
  method Two() returns (r: int)
    ensures r >= 0
  {
    var x: int, y: nat := *, *;
    r := y;
  }
  method End() {
    var x: nat := *;
  }
}
module B refines A {
  method NonNeg() returns (r: int) {
    var x := -1;  // error: not a nat
  }
  method Two() returns (r: int) {
    var x, y := -1, -1;  // error: the second value is not a nat
  }
  method End() ensures false {  // error: the end of the merged body is reachable
    var x := 1;
  }
}
