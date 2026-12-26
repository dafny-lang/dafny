// Correct refinements, for ../git-issue-6786-captured.dfy
abstract module A {
  const k: int := 1
  method Id(x: int) returns (r: int)
    ensures r == x
  {
    r := x;
  }
  // The new variables refine inherited ones, or are not used by the inherited code.
  method Refined(s: seq<int>) returns (r: int)
    requires |s| > 0
    ensures r in s
  {
    var i :| 0 <= i < |s|;
    var a: int, b: int := *, *;
    r := s[i];
    if * {
      r := s[i];
    }
  }
  // Variables of the inherited code with the same names
  method Same(x: int) returns (r: int)
    ensures r == 6
  {
    var y := 1;
    { var y := 2; assert y == 2; }
    var f := (y: int) => y + 1;
    var s := set y | y in [0, 1, 2];
    var z := match Some(y) case Some(y) => y + 1 case None => 0;
    var Some(w) := Some(y);
    assert forall y :: y in s ==> y < 3;
    ghost var g :| g == y;
    for y := 0 to 2 { }
    r := f(y) + z + w + var y := 1; y;
  }
  datatype Option = None | Some(value: int)
}

module B refines A {
  method Id(x: int) returns (r: int) {
    var y, k := 0, 5;
    if z :| z in [1] { var x := z; }
  }
  method Refined... {
    var i := 0;
    var a: int, b: int := 1, 2;
    ...;
    if a == 1 { var j := 3; }
  }
  method Same... { var x := 3; }
}

module C refines B {
  method Id... { ...; }
  method Same... { ...; var u := y; }
}

method Main() {
  var id := C.Id(5);
  var refined := C.Refined([7]);
  var same := C.Same(1);
  assert id == 5 && refined == 7 && same == 6;
  print id, " ", refined, " ", same, "\n";
}
