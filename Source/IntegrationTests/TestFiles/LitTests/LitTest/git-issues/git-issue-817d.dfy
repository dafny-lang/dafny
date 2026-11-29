// RUN: %testDafnyForEachResolver --expect-exit-code=2 "%s"


module M {
  datatype Result<T> = Failure(msg: string) | Success(value: T) {
    predicate IsFailure() { Failure? }
    function PropagateFailure(): Result<T> requires IsFailure() { this }
    function Extract(): T requires !IsFailure() { this.value }
  }

  method mm() returns (rr: Result<int>) {
    var a := new int[10];
    var r := Success(100);
    var k: int;

    a[1], k :- r, 0; // OK
    a[1..2], k :- r, 0; // ERROR
    a[ ..2], k :- r, 0; // ERROR
    a[ .. ], k :- r, 0; // ERROR
    a[1.. ], k :- r, 0; // ERROR
    var m := new int[10, 10];
    a[true], k :- r, 0; // ERROR, reported once
    m[true, 1], k :- r, 0; // ERROR, reported once
    a[1], k :- expect Success(true), 0; // ERROR, the extracted value is not an int
    m[1, 1], k :- expect Success(true), 0; // ERROR, the extracted value is not an int
    var s: seq<int> := [1, 2];
    s[0], k :- r, 0; // ERROR, not an array
  }
}
