// RUN: %testDafnyForEachCompiler "%s"

// In Go, the null of a trait, of object? and of an array type can be a nil interface, for which a type assertion panics

trait Parent extends object { }
class Child extends Parent { constructor() { } }
datatype Wrapper = Wrapper(parent: Parent?)

function Get<X>(s: seq<X>): X requires |s| > 0 { s[0] }
predicate AllIn<X(==)>(s: seq<X>, t: set<X>) { forall x | x in s :: x in t }

method Main() {
  var child := new Child();

  var s: seq<Parent?> := [null, child];
  var p: Parent? := s[0];
  print p == null, " ", s[1] == child, " ", Get(s) == null, "\n";

  var m: map<int, Parent?> := map[1 := null];
  p := m[1];
  var tuple: (Parent?, int) := (null, 1);
  var (q, n) := tuple;
  print p == null, " ", q == null, "\n";

  var b := new int[3];
  var arrays: seq<array?<int>> := [null, b];
  var a: array?<int> := arrays[0];
  print a == null, " ", arrays[1] == b, "\n";

  var objects: seq<object?> := [null, child];
  print objects[0] == null, " ", objects[1] == child, "\n";

  var wrappers := [Wrapper(null), Wrapper(child)];
  print wrappers[0].parent == null, " ", wrappers[1].parent == child, "\n";

  print forall x | x in s :: x == null, " ", exists w: Wrapper | w in wrappers :: w.parent == null, " ", AllIn(s, {null, child}), "\n";
}
