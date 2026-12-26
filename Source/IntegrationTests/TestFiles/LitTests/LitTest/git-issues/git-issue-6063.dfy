// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %exits-with 4 %verify --relax-definite-assignment "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"

// None of these needs a definite-assignment check, so each assigned() holds.

method Initialized() {
  var x := 3;
  assert assigned(x);
}

method InParameter(a: int) {
  assert assigned(a);
}

method OutParameter() returns (r: int)
  ensures assigned(r)
{
  r := 0;
}

predicate P(i: int) { true }

lemma BoundVariable()
  ensures forall i: int :: P(i) ==> assigned(i)
{
}

class BeforeNew {
  var f: int
  function G(): int { 1 }

  constructor () {
    assert assigned(f) && assigned(G);
  }
}

// y is never assigned, so assigned(y) must not be provable wherever its tracker has to reach.

method Direct<T>() {
  var y: T;
  assert assigned(y); // error
}

method InLambda<T>() {
  var y: T;
  var f := () => assigned(y);
  assert f(); // error
}

method InBy<T>() {
  var y: T;
  assert true by { assert assigned(y); } // error
}

method InInvariant<T>(a: T) {
  var y: T;
  var i := 0;
  while i < 2
    invariant assigned(y) // error: on entry
  {
    y := a;
    i := i + 1;
  }
}

method InForallEnsures<T>() {
  var y: T;
  forall i | P(i)
    ensures assigned(y) // error
  {
  }
}

class AfterNew<T> {
  constructor () {
    var y: T;
    new;
    assert assigned(y); // error
  }
}

// Only --relax-definite-assignment lets these count as assigned without an assignment.

method AutoInitializable() {
  var x: int;
  assert assigned(x); // error without --relax-definite-assignment
}

method GhostNonempty<T(00)>() {
  ghost var t: T;
  assert assigned(t); // error without --relax-definite-assignment
}
