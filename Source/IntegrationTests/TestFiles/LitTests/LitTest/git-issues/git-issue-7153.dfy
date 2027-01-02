// RUN: %testDafnyForEachResolver --expect-exit-code=2 "%s"

lemma L()
  ensures (assert false by { return; } true) && (var y: int :| y != y; true)
{
}

lemma BodyReturn()
  ensures false
{
  var x := (assert true by { return; } 0);
  assert false;
}

twostate lemma TwostateEnsReturn()
  ensures (assert false by { return; } true)
{
}

ghost method GhostMethodEnsReturn()
  ensures (assert false by { return; } true)
{
}

lemma NestedReturn()
  ensures (assert (assert false by { return; } true) by { return; } true)
{
}

lemma CalcHintReturn()
  ensures (calc {
    true;
    == {
      assert false by { return; }
    }
    true;
  } true)
{
}

method NonGhostMethodEnsReturn()
  ensures (assert false by { return; } true)
{
}

iterator GhostIter() yields (x: int) {
  ghost var y := (assert true by { yield; } 0);
}

lemma ValidLemma(x: int) {
  if x == 0 {
    return;
  }
  assert true by {}
}
