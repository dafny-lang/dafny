// RUN: %testDafnyForEachCompiler --refresh-exit-code=0 "%s"

// Set comprehensions whose terms produce equal values in different ways, which a runtime can represent differently.
// The set must hold each value once. Each comprehension has more terms than a runtime may compare directly instead of
// hashing them.

datatype Box = Box(i: int)
datatype Named = Named(name: string)
class Cell {
  constructor () {}
}
newtype Byte = x | 0 <= x < 256

method Main() {
  Strings();
  Collections();
  Numbers();
  References();
}

method Report(name: string, actual: int, expected: int) {
  print name, ": ", actual, "\n";
  expect actual == expected;
}

method Strings() {
  var built := ['a'] + ['b'];
  var strings := set i | 0 <= i < 30 :: if i % 3 == 0 then "ab" else if i % 3 == 1 then built else "ab"[..1] + "b";
  Report("strings", |strings|, 1);
  expect "ab" in strings && built in strings;
  var nested := set i | 0 <= i < 30 :: if i % 2 == 0 then ["ab", "c"] else [built, ['c']];
  Report("sequences of strings", |nested|, 1);
  var short := set i | 0 <= i < 1000 :: [('a' as int + i % 10) as char];
  Report("one-char strings", |short|, 10);
  var integers := set i | 0 <= i < 200 :: if i < 100 then [i % 10] else [i % 10] + [];
  Report("integer sequences", |integers|, 10);
}

method Collections() {
  var sets := set i | 0 <= i < 30 :: if i % 2 == 0 then {1, 2, 3} else {3, 2, 1};
  Report("sets", |sets|, 1);
  var setsOfStrings := set i | 0 <= i < 30 :: if i % 2 == 0 then {"ab", "c"} else {['c'], ['a'] + ['b']};
  Report("sets of strings", |setsOfStrings|, 1);
  var m := multiset{1, 2};
  var multisets := set i | 0 <= i < 30 :: if i % 2 == 0 then multiset{1} else m[2 := 0];
  Report("multisets", |multisets|, 1);
  var maps := set i | 0 <= i < 30 :: if i % 2 == 0 then map[1 := "a", 2 := "b"] else map[2 := "b"][1 := ['a']];
  Report("maps", |maps|, 1);
  var tuples := set i | 0 <= i < 30 :: if i % 2 == 0 then (1, "ab") else (1, ['a'] + ['b']);
  Report("tuples", |tuples|, 1);
  var fromSequence := multiset(seq(30, i => if i % 2 == 0 then "ab" else ['a'] + ['b']));
  Report("multiset of strings", fromSequence["ab"], 30);
  var counts := multiset(seq(1000, i => i % 10));
  Report("multiset of integers", counts[3], 100);
}

method Numbers() {
  var big := set i | 0 <= i < 30 :: if i % 2 == 0 then Pow2(100) else 2 * Pow2(99);
  Report("big integers", |big|, 1);
  var ints := set i | 0 <= i < 10000 :: i % 100;
  Report("integers", |ints|, 100);
  var negatives := set i | -100 <= i < 100 :: i / 10;
  Report("negative integers", |negatives|, 20);
  var bytes := set i | 0 <= i < 1000 :: (i % 256) as Byte;
  Report("native integers", |bytes|, 256);
  var bitvectors := set i | 0 <= i < 1000 :: (i % 256) as bv8;
  Report("bitvectors", |bitvectors|, 256);
  var chars := set c: char {:trigger Id(c)} | 'a' <= c <= 'z' :: Id(c);
  Report("chars", |chars|, 26);
  var booleans := set i | 0 <= i < 10 :: i % 2 == 0;
  Report("booleans", |booleans|, 2);
}

function Id<T>(x: T): T {
  x
}

function Pow2(n: nat): int {
  if n == 0 then 1 else 2 * Pow2(n - 1)
}

method References() {
  var boxes := set i | 0 <= i < 1000 :: Box(i % 10);
  Report("datatype values", |boxes|, 10);
  var names := set i | 0 <= i < 30 :: if i % 2 == 0 then Named("ab") else Named(['a'] + ['b']);
  Report("datatype values with strings", |names|, 1);
  var inSequences := set i | 0 <= i < 30 :: if i % 2 == 0 then [Box(1)] else [Box(1)] + [];
  Report("sequences of datatype values", |inSequences|, 1);
  var c0 := new Cell();
  var c1 := new Cell();
  var cells := set i | 0 <= i < 30 :: if i % 3 == 0 then c0 else c1;
  Report("objects", |cells|, 2);
  var c2: Cell? := c0;
  var nullable := set i | 0 <= i < 30 :: if i % 3 == 0 then null else c2;
  Report("objects and null", |nullable|, 2);
  var a0 := new int[1];
  var a1 := new int[1];
  var arrays := set i | 0 <= i < 30 :: if i % 3 == 0 then a0 else a1;
  Report("arrays", |arrays|, 2);
}
