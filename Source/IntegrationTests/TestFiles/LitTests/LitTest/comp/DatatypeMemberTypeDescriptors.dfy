// RUN: %testDafnyForEachCompiler "%s"

type Odd = x: int | x % 2 == 1 witness 1

// D has no field of type T, so a D<int> value is also a D<Odd> value
datatype D<T(0)> = D(x: int, y: int) {
  method Get() returns (r: T) {
    var a := new T[1];
    r := a[0];
  }
}

method Main() {
  var b: D<int> := D(1, 2);
  var e: D<Odd> := b;
  var r := e.Get(); // the default value of Odd, not of int
  print r, "\n";
}
