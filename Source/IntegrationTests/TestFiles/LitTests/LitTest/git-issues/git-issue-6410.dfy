// RUN: %exits-with 4 %verify --reads-clauses-on-methods "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

class Cell { var data: nat }

// Calling GetArrow reads c; the function it returns reads nothing.
function GetArrow(c: Cell): int -> int
  reads c
{
  _ => 0
}

method ArrayInitializer(c: Cell)
  reads {}
{
  var init := (_: int) reads c => c.data;
  var a := new int[1](init);  // error: insufficient reads clause
  var m := new int[2, 2]((_, _) reads c => c.data);  // error: insufficient reads clause
}

method ArraySize(c: Cell)
  reads {}
{
  var a := new int[c.data];  // error: insufficient reads clause
}

method ArrayInitializerExpression(c: Cell)
  reads {}
{
  var a := new int[5](GetArrow(c));  // error: insufficient reads clause
}

method ArrayDisplay(c: Cell)
  reads {}
{
  var a := new int[1] [c.data];  // error: insufficient reads clause
}

method ForLoopUpperBound(c: Cell)
  reads {}
{
  for i := 0 to c.data {}  // error: insufficient reads clause
}

method ForLoopLowerBound(c: Cell)
  reads {}
  decreases *
{
  for i := c.data to * {}  // error: insufficient reads clause
}

method ModifyStatement(s: set<Cell>)
  reads {}
  modifies s
{
  modify set c | c in s && c.data == 0;  // error: insufficient reads clause
}

method LoopModifies(s: set<Cell>)
  reads {}
  modifies s
{
  for i := 0 to 1
    modifies set c | c in s && c.data == 0  // error: insufficient reads clause
  {
  }
}

method OpaqueBlockModifies(s: set<Cell>)
  reads {}
  modifies s
{
  opaque
    modifies set c | c in s && c.data == 0  // error: insufficient reads clause
  {
  }
}

method InFrame(c: Cell)
  reads c
{
  var a := new int[c.data](_ reads c => c.data);
}
