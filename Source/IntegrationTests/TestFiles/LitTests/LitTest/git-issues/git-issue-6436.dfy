// RUN: %build -t:lib "%s" --output "%t.doo" > "%t"
// RUN: %verify "%t.doo" >> "%t"
// RUN: %resolve --print:- "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"

// In each case below, a comprehension is followed by something that reloading the .doo file would read as part
// of it if its parentheses were not printed: ", x" or ":: t" after a set comprehension without a term (another
// bound variable, or its term), and ":= v" after a map comprehension (its value).

predicate g(x: set<nat>, y: nat)
predicate Arguments(x: set<nat>, y: nat) { g((set i <- x), y) }

class C {
  constructor (x: set<nat>, y: nat) { }
}
method New(x: set<nat>, y: nat) { var c := new C((set i <- x), y); }

function Display(x: set<nat>, y: set<nat>): set<set<nat>> { {(set i <- x), y} }

function MapValue(x: set<nat>, k: nat): map<nat, set<nat>> { map[0 := (set i <- x), k := {}] }

datatype R = R(a: set<nat>, b: nat)
function Update(r: R, x: set<nat>, n: nat): R { r.(a := (set i <- x), b := n) }

function Frame(s: set<object>, o: object): int reads (set c <- s), o { 0 }

function LambdaFrame(s: set<object>, o: object): int ~> int { (u: int) reads (set c <- s), o => u }

method Print(x: set<nat>, n: nat) { print (set i <- x), n; }

method Expect(x: set<nat>, n: nat) { expect n in (set i <- x), n; }

method Return(x: set<nat>, n: nat) returns (a: set<nat>, b: nat) { return (set i <- x), n; }

method Assign(x: set<nat>, n: nat) returns (a: set<nat>, b: nat) { a, b := (set i <- x), n; }

datatype Result<T> = Success(value: T) | Failure {
  predicate IsFailure() { Failure? }
  function PropagateFailure<U>(): Result<U> requires IsFailure() { Failure }
  function Extract(): T requires !IsFailure() { value }
}
function Get(): Result<nat> { Failure }
method OrReturn(x: set<nat>, n: nat) returns (r: Result<nat>) {
  var v, a, b :- Get(), (set i <- x), n;
  r := Success(v);
}

method DefaultValue(a: set<nat> := (set i <- {1}), b: nat := 0) { }

function SetRange(s: set<nat>): set<nat> { set x | x in s && x in (set i <- s) :: x + 1 }

method ForallRange(s: set<nat>) { assert forall x | x in s && x in (set i <- s) :: x >= 0; }

function MapRange(s: set<nat>): map<nat, nat> { map x | x in s && x in (set i <- s) :: x }

function MapKey(s: set<nat>): map<map<nat, nat>, nat> { map[(map i | i in s :: i) := 1] }

function UpdateIndex(m: map<map<nat, nat>, nat>, s: set<nat>): map<map<nat, nat>, nat> { m[(map i | i in s :: i) := 1] }

function MapComprehensionKey(s: set<nat>): map<map<nat, nat>, nat> { map x | x in s && x == 0 :: (map i | i in s :: i) := x }
