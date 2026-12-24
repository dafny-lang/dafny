// RUN: %testDafnyForEachCompiler "%s" -- --type-system-refresh=true --general-newtypes=true

newtype Id = s: string | |s| <= 16
newtype ShortId = id: Id | |id| <= 8
newtype Ids = s: set<int> | |s| <= 16

datatype Person = Person(id: Id, age: int)
datatype Wrapper = Wrapper(id: Id)
datatype Group = Group(id: ShortId, ids: Ids)

method Main() {
  var x: Id := "ab";
  var y: Id := ("a" + "b") as Id;
  print Person(x, 30) == Person(y, 30), " ", Person(y, 30) in {Person(x, 30)}, "\n";
  print Wrapper(x) == Wrapper(y), " ", Wrapper(x) != Wrapper(y), " ", match y { case "ab" => true case _ => false }, "\n";
  var g := Group("ab", {1, 2});
  print g == Group(("a" + "b") as ShortId, ({2} + {1}) as Ids), " ", g == Group("ac", {1, 2}), " ", g == Group("ab", {1, 3}), "\n";
}
