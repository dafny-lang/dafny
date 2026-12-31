// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

type Flip<X, Y> = array<Y>
type Flip2<X, Y> = array2<Y>

method M() returns (r: int) ensures r == -1 { r := -1; }

method Array(a: Flip<int, nat>)
  requires a.Length > 0
  modifies a
{
  a[0] := M(); // error: -1 is not a nat
}

method Array2(a: Flip2<int, nat>)
  requires a.Length0 > 0 && a.Length1 > 0
  modifies a
{
  a[0, 0] := M(); // error: -1 is not a nat
}
