// RUN: %testDafnyForEachResolver --expect-exit-code=2 "%s"

method M() {
  var x := 17;
  assert labRec: x == 17 by { reveal labRec; }  // error: labRec is not in scope here
  assert L: (reveal L; x == 17);  // error: L is not in scope here
}
