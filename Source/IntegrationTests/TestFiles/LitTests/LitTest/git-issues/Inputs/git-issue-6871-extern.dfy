// Used by git-issue-6871.dfy: --test-assumptions checks the contract of an external method that an iterator calls

module {:extern "Externs"} Externs {
  method {:extern} Positive(x: int) returns (y: int)
    ensures y > 0
}

iterator I() yields (z: int) {
  z := Externs.Positive(2);
  yield;
}

method Main() {
  var i := new I();
  var more := i.MoveNext();
  if more { print i.z, "\n"; }
}
