// RUN: %testDafnyForEachResolver "%s"

trait Number extends object { }
class Integer extends Number { }

method M(i: Integer, j: Integer) returns (r: bool)
  ensures r
{
  var a: (Number, Integer) := (i, j);
  var b: (Integer, Number) := (i, j);
  return a == b;
}

method Nested(i: Integer, j: Integer) returns (r: bool)
  ensures r
{
  var a: set<(Number, Integer)> := {(i, j)};
  var b: set<(Integer, Number)> := {(i, j)};
  return a == b;
}

method In(i: Integer, j: Integer, s: set<(Integer, Number)>) returns (r: bool)
  requires (i, j) in s
  ensures r
{
  var a: (Number, Integer) := (i, j);
  return a in s;
}

ghost predicate Contravariant(f: (Number, Integer) -> int, g: (Integer, Number) -> int) {
  f == g
}

codatatype Stream<+T> = Cons(head: T, tail: Stream<T>)

ghost predicate PrefixEquality(k: nat, s: Stream<(Number, Integer)>, t: Stream<(Integer, Number)>) {
  s ==#[k] t
}
