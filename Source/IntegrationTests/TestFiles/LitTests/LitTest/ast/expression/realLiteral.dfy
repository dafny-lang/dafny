// RUN: %resolve --allow-warnings "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

class Cell { var data: int }

method M(c: Cell, x: real)
  requires x == 5.
  modifies c
{
  for i := 0 to 10
  c.data := 1;
  match x
  case 5. =>
  case -5. =>
  case _ =>
}
