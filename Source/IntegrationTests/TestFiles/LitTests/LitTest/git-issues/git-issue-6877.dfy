// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"

function Recursion(x: int): nat {
  multiset{1}[Recursion(x)] // error: termination
}

method Division(m: multiset<int>, z: int) {
  print m[1 / z]; // error: division by zero
}

class Cell { var data: int }

function Reads(m: multiset<int>, c: Cell): nat {
  m[c.data] // error: reads
}

// In a postcondition, Result(m) designates the result, so it needs no termination check
function Result(m: multiset<int>): int
  ensures m[Result(m)] >= 0
{
  0
}
