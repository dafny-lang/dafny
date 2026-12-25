// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"

class Cell { var data: int }

function Positive(x: int): int
  requires 0 < x
{
  x
}

function Recursion(x: int): (r: nat)
  ensures false
{
  multiset{1}[Recursion(x)] // error: termination
}

method Division(m: multiset<int>, z: int) {
  print m[1 / z], "\n"; // error: division by zero
}

function Precondition(m: multiset<int>, z: int): nat {
  m[Positive(z)] // error: precondition
}

function Reads(m: multiset<int>, c: Cell): nat {
  m[c.data] // error: reads
}

function InnerIndex(m: multiset<int>, z: int): nat {
  m[m[1 / z]] // error: division by zero
}

method Specification(m: multiset<int>, z: int)
  requires m[1 / z] == 0 // error: division by zero

// The index and the value of an update

function UpdateIndex(m: multiset<int>, z: int): multiset<int> {
  m[1 / z := 1] // error: division by zero
}

function UpdateValue(m: multiset<int>, z: int): multiset<int>
  requires 0 <= z
{
  m[1 := 1 / z] // error: division by zero
}

// Accepted

function Terminating(m: multiset<int>, x: nat): nat {
  if x == 0 then m[0] else m[Terminating(m, x - 1)]
}

function Guarded(m: multiset<int>, z: int): nat {
  if z != 0 && m[1 / z] == 0 then m[Positive(z * z)] else 0
}

function AllowedReads(m: multiset<int>, c: Cell): nat
  reads c
{
  m[c.data] + m[m[c.data]]
}

lemma Absent(m: multiset<int>, x: int)
  requires x !in m
  ensures m[x] == 0
{
}
