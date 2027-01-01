// RUN: %exits-with 3 %run --target py "%s" --input %S/PythonIteratorExceptions.py > "%t"
// RUN: %diff "%s.expect" "%t"

// An error raised by an iterator body must not make MoveNext() return false,
// since the verifier then assumes the iterator's "ensures" clause.

module {:extern "PythonIteratorExceptions"} PythonIteratorExceptions {
  method {:extern} Fail() // raises a TypeError
}

iterator NoYield() yields (x: int) ensures x == 1 {
  x := 1;
}

iterator FailingBody(b: bool) yields (x: int) ensures x == 1 {
  if b { yield; }
  PythonIteratorExceptions.Fail();
  x := 1;
}

method Main() {
  var a := new NoYield();
  var more := a.MoveNext();
  print more, " ", a.x, "\n"; // false 1

  var b := new FailingBody(false);
  more := b.MoveNext(); // halts with the TypeError
  assert !more ==> b.x == 1;
  print more, " ", b.x, "\n";
}
