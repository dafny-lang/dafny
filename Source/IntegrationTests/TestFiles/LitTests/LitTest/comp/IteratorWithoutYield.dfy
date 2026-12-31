// RUN: %testDafnyForEachCompiler "%s"

// The body of an iterator without "yield" runs on the first MoveNext, not in the constructor

class Cell {
  var f: int
  constructor () { f := 0; }
}

iterator NoYield(c: Cell) yields (x: int)
  modifies c
{
  c.f := 5;
}

method Main() {
  var c := new Cell();
  var it := new NoYield(c);
  print c.f, "\n";
  var more := it.MoveNext();
  print more, " ", c.f, "\n";
}
