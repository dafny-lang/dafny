// RUN: %testDafnyForEachCompiler --refresh-exit-code=0 "%s"

// The default value of D<Z> needs no type descriptor for Z, which only has to be nonempty.

newtype N<X(00)> = i: int | i == 0
datatype D<Y(00)> = A(n: N<Y>, t: (ghost Y, int))

method Make<Z(00)>() returns (d: D<Z>) {
  var a := new D<Z>[1];
  d := a[0];
}

method Main() {
  var d := Make<int>();
  print d, "\n";
}
