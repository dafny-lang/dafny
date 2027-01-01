// RUN: %testDafnyForEachResolver --expect-exit-code=2 "%s" -- --allow-deprecation

abstract module A {
  const k := 1

  method Parameter(x: int) returns (r: int)
    ensures r == x
  {
    r := x;
    r := x;
  }

  method Constant() returns (r: int)
    ensures r == 1
  {
    if * { r := k; } else { r := 1; }
  }

  method Pattern(n: int) returns (r: int)
    ensures n != k ==> r == 0
  {
    match n
    case k => r := 1;
    case _ => r := 0;
  }

  method Inherited(s: seq<int>)
    requires s == [1]
  {
    var x := 1;
    var i :| 0 <= i < |s|;
    assert forall y :: y in s ==> x == y == s[i];
  }

  method NoBody()
    ensures forall x: int :: x == x
}

module B refines A {
  method Parameter(x: int) returns (r: int) {
    var x := 0; // error: the inherited "r := x" would refer to it
  }

  method Constant() returns (r: int) {
    if k :| k == 2 { } else { } // error: the inherited "r := k" would refer to it
  }

  method Pattern(n: int) returns (r: int) {
    var k := 2; // error: the inherited "case k" would refer to it
  }

  method Inherited(s: seq<int>) {
    ...;
    var i := 0; // refines the inherited i
    i := 1; // error: the inherited assertion uses i
    var k := 2; // the inherited body does not use k
    assert {:myattr k} ...; // this attribute is the refining module's own
  }

  method NoBody() { }
}
