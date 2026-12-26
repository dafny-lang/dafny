// For ../git-issue-6786-captured.dfy: the ends of the merged bodies are reachable.
abstract module A {
  method Id(x: int) returns (r: int)
    ensures r == x
  {
    r := x;
  }
  method Refined(s: seq<int>) returns (r: int)
    requires |s| > 0
    ensures r in s
  {
    var i :| 0 <= i < |s|;
    r := s[i];
  }
}

module B refines A {
  method Id... ensures false {  // error
    var y := 0;
  }
  method Refined... ensures false {  // error
    var i := 0;
  }
}
