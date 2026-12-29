// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"

class C { var x: int }

iterator A(c: C) yields (y: int)
  reads c
  yield ensures assert c.x - c.x == 0; true
  ensures assert c.x - c.x == 0; true
{
  yield 1;
}

iterator B(c: C) yields (y: int)
  reads c
  yield ensures assert c.x == 0; true // error
  ensures assert c.x == 1; true // error
{
  yield 1;
}
