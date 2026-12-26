// Correct refinements, for ../git-issue-6786-dropped.dfy
abstract module A {
  method One() returns (r: int)
    ensures r == 1
  {
    var x: int;
    x := 1;
    r := x;
  }
  method Labeled() returns (r: int)
    ensures r == 1
  {
    var x :| x == 0;
    label L:
    x := x + 1;
    r := x;
  }
}

module B refines A {
  method One() returns (r: int) {
    var x := 0;
    if { case true => { } }
    while decreases 0 { case false => { } }
    for i := 0 to 1 { }
    label M: assert x == 0;
  }
  // The second label is that of the refined module. The first one is new.
  method Labeled... {
    var x := 0;
    label K: assert x == 0;
    label L: assert x == 0;
  }
}

method Main() {
  var one := B.One();
  var labeled := B.Labeled();
  assert one == labeled == 1;
  print one, " ", labeled, "\n";
}
