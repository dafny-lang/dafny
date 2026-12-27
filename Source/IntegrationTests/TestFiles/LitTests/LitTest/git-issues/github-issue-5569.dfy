// RUN: %testDafnyForEachCompiler "%s" -- --type-system-refresh --general-traits=datatype

// These types come before the traits that they extend
class C extends T<int>, U {
  constructor () {}
}

datatype D extends V = D(x: int)

trait T<X> {
  function Id(x: X): X { x }
}

trait U extends object {
  method M() { print "U\n"; }
}

trait V {
  function F(): int { 7 }
}

method Main() {
  var c := new C();
  var o: object := c;
  c.M();
  print c.Id(4), " ", o is U, " ", D(1).F(), "\n";
}
