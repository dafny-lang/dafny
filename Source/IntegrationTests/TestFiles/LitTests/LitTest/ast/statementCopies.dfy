// RUN: %verify "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

predicate Q<T(!new)>(y: T)

function Guarded<T(!new)>(t: T): int
  requires (assert true by {
    if y: T :| Q(y) { assert Q(y); }
    if case y: T :| Q(y) => assert Q(y); case true =>
    forall y: T {:trigger Q(y)} | Q(y) ensures Q(y) { }
  } true)
{
  0
}

// {:autoReq} copies the precondition with T := int, which gives each y in the copy a new variable
function {:autoReq} CallsGuarded(n: int): int {
  Guarded(n)
}
