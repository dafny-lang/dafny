// RUN: %build -t:lib --rprint "%t.dprint" "%s" --output "%t.doo" > "%t"
// RUN: %verify "%t.doo" >> "%t"
// RUN: %diff "%s.expect" "%t"

datatype D = A(x: int) | B

method M(d: D) returns (r: int) {
  match d
  case A(x) => r := x;
  case B => r := 0;
}
