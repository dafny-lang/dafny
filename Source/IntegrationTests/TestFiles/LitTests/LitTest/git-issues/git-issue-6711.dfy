// RUN: %testDafnyForEachCompiler "%s" -- --type-system-refresh=true --general-newtypes=true

newtype Id = s: string | |s| <= 16
newtype ShortId = id: Id | |id| <= 8
newtype Ids = s: set<int> | |s| <= 16

datatype Person = Person(id: Id, age: int)
datatype Wrapper = Wrapper(id: Id)
datatype Nested = Nested(id: ShortId, age: int)
datatype Group = Group(ids: Ids, age: int)

method Main() {
  TestSequence();
  TestNestedNewtype();
  TestSet();
}

method TestSequence() {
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

method TestNestedNewtype() {
  var x: ShortId := "ab";
  var y: ShortId := ("a" + "b") as ShortId;
  var z: ShortId := "ac";
  var p := Nested(x, 30);
  var q := Nested(y, 30);
  assert z[1] == 'c';
  assert p == q && q in {p} && p != Nested(z, 30);
  print p == q, " ", q in {p}, " ", p == Nested(z, 30), "\n";
}

method TestSet() {
  var x: Ids := {1, 2};
  var y: Ids := ({2} + {1}) as Ids;
  var z: Ids := {1, 3};
  var p := Group(x, 30);
  var q := Group(y, 30);
  assert 3 in z;
  assert p == q && q in {p} && p != Group(z, 30);
  print p == q, " ", q in {p}, " ", p == Group(z, 30), "\n";
}
