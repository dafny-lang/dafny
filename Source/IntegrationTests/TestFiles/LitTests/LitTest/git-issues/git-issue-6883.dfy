// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"

// Arguments of {:error} that are not string literals are ignored, each on its own.

method AssertSecond(b: bool) {
  assert {:error "custom message", if b then "x" else "y"} b; // error, with the custom message
}

method AssertSecondOtherLiteral(b: bool) {
  assert {:error "custom message", 3} b; // error, with the custom message
}

method AssertFirst(b: bool) {
  assert {:error if b then "x" else "y", "success"} b; // error, with the default message
}

method AssertBoth(b: bool) {
  assert {:error if b then "x" else "y", if b then "x" else "y"} b; // error, with the default message
}

method AssertLiterals(b: bool) {
  assert {:error "custom message", "success"} b; // error, with the custom message
}

method AssertHolds(b: bool) {
  assert {:error "custom message", if b then "x" else "y"} b || !b;
}

method Requires(b: bool)
  requires {:error "custom requires", if b then "x" else "y"} b
{
}

method CallRequires(b: bool) {
  Requires(true);
  Requires(b); // error, with the custom message
}

method Ensures(b: bool) returns (r: bool)
  ensures {:error "custom ensures", if b then "x" else "y"} r
{
  r := b;
} // error, with the custom message

method Invariant(b: bool) {
  var c := true;
  for i := 0 to 10
    invariant {:error "custom invariant", if b then "x" else "y"} c // error, with the custom message
  {
    c := b;
  }
}

function FunctionSpec(b: bool): (r: bool)
  requires {:error "custom function requires", if b then "x" else "y"} b
  ensures {:error "custom function ensures", if b then "x" else "y"} !r // error, with the custom message
{
  b
}

method CallFunction(b: bool) {
  var r := FunctionSpec(b); // error, with the custom message
}

iterator YieldEnsures(b: bool) yields (r: bool)
  requires {:error "custom iterator requires", if b then "x" else "y"} b
  yield ensures {:error "custom yield ensures", if b then "x" else "y"} r
{
  r := false;
  yield; // error
}

iterator IteratorEnsures(b: bool) yields (r: int)
  ensures {:error "custom iterator ensures", if b then "x" else "y"} b
{
  yield 1;
} // error

predicate P(i: int, b: bool) {
  b
}

lemma ForallEnsures(b: bool) {
  forall i: int
    ensures {:error "custom forall ensures", if b then "x" else "y"} P(i, b) // error
  {
  }
}

trait Tr {
  method Overridden(b: bool)
    requires {:error "custom trait requires", if b then "x" else "y"} b
    ensures {:error "custom trait ensures", if b then "x" else "y"} b
}

class Cl extends Tr {
  method Overridden(b: bool)
    requires {:error "custom class requires", if b then "x" else "y"} b || b
    ensures {:error "custom class ensures", if b then "x" else "y"} b && b
  {
  }
}

// An argument of {:timeLimitMultiplier} that is not an integer literal is ignored.

method {:timeLimitMultiplier "x"} MultiplierString() {
  assert false; // error
}

method {:timeLimitMultiplier true} MultiplierBool() {
}

method {:timeLimitMultiplier 3.5} MultiplierReal() {
}

method {:timeLimitMultiplier null} MultiplierNull() {
}

method {:timeLimitMultiplier 1 + 1} MultiplierExpression() {
}

method {:timeLimitMultiplier 2} MultiplierInteger() {
}

// Attributes of a match statement and of the ensures clauses of a forall statement are resolved.

method OtherAttributes(b: bool, n: nat) {
  match {:myAttribute if b then 1 else 2} n {
    case {:myAttribute if b then 1 else 2} 0 =>
    case _ =>
  }
  forall i: int
    ensures {:myAttribute if b then i else 2} P(i, true)
  {
  }
}
