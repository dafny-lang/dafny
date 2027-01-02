// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"

// Like an added `return`, a `:-` that a refining module adds to a body is checked against the inherited postcondition.

module A {
  datatype Result = Failure | Success(value: int) {
    predicate IsFailure() { Failure? }
    function PropagateFailure(): Result { this }
    function Extract(): int requires Success? { value }
  }
  method Bad() returns (r: Result)
    ensures r == Success(1)
  {
    r := Success(1);
  }
  method Good() returns (r: Result)
    ensures r.Success? ==> r.value == 1
  {
    r := Success(1);
  }
}

module B refines A {
  method Bad() returns (r: Result) {
    var x :- Failure; // error: postcondition
  }
  method Good() returns (r: Result) {
    var x :- Failure;
  }
}

// The statement that B added is cloned into C, and is an error there too.
module C refines B {
  method Bad() returns (r: Result) {
  }
}
