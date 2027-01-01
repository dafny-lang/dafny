// RUN: %testDafnyForEachCompiler "%s"

datatype Inner = A(v: int) | B
datatype D = C(x: Inner)

method Disjunctive(n: int, disjunctiveMatch0: int) returns (r: int)
{
  match n {
    case 1 | 2 => r := disjunctiveMatch0;
    case _ => r := 0;
  }
}

method Nested(d: D, match0: int, x0: int) returns (r: int)
{
  match d {
    case C(A(v)) => r := match0 + x0;
    case C(B) => r := 0;
  }
}

method Main() {
  var r := Disjunctive(1, 42);
  var s := Nested(C(A(7)), 1, 42);
  print r, " ", s, "\n";
}
