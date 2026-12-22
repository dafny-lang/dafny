// NONUNIFORM: C# equality code generation regression
// RUN: %run --target cs "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

newtype Id = s: string | |s| <= 16
datatype Person = Person(id: Id, age: int)
datatype Wrapper = Wrapper(id: Id)

method Main() {
  var x: Id := "ab";
  var y: Id := ("a" + "b") as Id;
  var z: Id := "ac";
  var p := Person(x, 30);
  var q := Person(y, 30);
  assert p == q && q in {p};
  assert Wrapper(x) == Wrapper(y) && Wrapper(x) != Wrapper(z);
  print p == q, " ", q in {p}, "\n";
  print Wrapper(x) == Wrapper(y), " ", Wrapper(x) != Wrapper(y), " ", Wrapper(x) != Wrapper(z), "\n";
}
