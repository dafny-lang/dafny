// Used by git-issue-6871.dfy: each assumption in an iterator is reported once, like the one in a method, and a loop
// or forall statement without a body is not compiled

method InMethod() returns (ghost x: int) {
  x := *;
  assume {:axiom} x == 2;
}

predicate No(i: int) { false }

iterator Assume() yields (ghost x: int) {
  if true {
    assume {:axiom} x == 2;
  }
  yield;
}

iterator Forall() yields (x: int) ensures false {
  forall i: int ensures No(i)
  assert No(0);
  yield;
}

iterator Loop(n: nat) yields (x: int) ensures n == 0 {
  while n != 0
    decreases 0
  yield;
}

iterator Only() yields (x: int) {
  assert {:only} true;
}

// Negative control: no assumption of its own
iterator None(x: int) yields (y: int) requires x > 0 yield requires x > 1 {
  assert x > 0;
  match x { case 1 => case _ => yield; }
}

method Main() {
  var i := new Forall();
  var more := i.MoveNext();
  if !more {
    assert false;
  }
  var j := new Loop(1);
  more := j.MoveNext();
  if !more {
    print 1 / 0;
  }
  print "both iterators yielded\n";
}
