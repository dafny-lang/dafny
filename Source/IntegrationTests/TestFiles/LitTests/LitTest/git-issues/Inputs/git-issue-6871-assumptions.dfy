// Used by git-issue-6871.dfy

iterator {:verify false} Assume() {
  if true {
    assume {:axiom} false;
  }
}

iterator Loop() {
  var i := 0;
  while i < 1
    invariant i == 0
  assert false;
}
