// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"

method ErrorWithNonStringFirstArgument() {
  assert {:error 3} false; // error: assertion could not be proved
}

method ErrorWithNonStringSecondArgument() {
  assert {:error "custom message", 3} false; // error: custom message
}

method {:timeLimitMultiplier 1.5} TimeLimitMultiplierNotAnInteger() {
  assert false; // error
}

method MatchAttribute(n: nat) {
  match {:myAttribute n} n {
    case _ =>
  }
}

lemma ForallEnsuresAttribute(s: seq<int>) {
  forall i | 0 <= i < |s|
    ensures {:myAttribute i} s[i] == s[i]
  {
  }
}

iterator IteratorReadsAttribute()
  reads {:myAttribute {1}} {} // unlike a variable's, the type of a set display is inferred
{
}
