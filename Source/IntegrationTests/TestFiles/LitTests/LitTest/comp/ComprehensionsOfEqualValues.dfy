// RUN: %testDafnyForEachCompiler --refresh-exit-code=0 "%s"

// Sets and multisets of values that are equal but produced in different ways, which a runtime can represent
// differently. Most are built from enough values that a runtime hashes them instead of comparing each with every
// other.

// Not an erasable datatype wrapper, which would be compiled as the type of its only field
datatype Pair = Pair(i: int, j: int)
class Cell {
  constructor () {}
}
trait Tr extends object {}
class TrCell extends Tr {}
newtype Byte = x | 0 <= x < 256

method Main() {
  var strings := set i | 0 <= i < 60 :: Name(i % 20, i / 20);
  Report("strings", |strings|, 20);
  var long := set i | 0 <= i < 40 :: if i < 20 then Long(i % 20) else Copy(Long(i % 20));
  Report("long strings", |long|, 20);
  var sets := set i | 0 <= i < 40 :: if i < 20 then {i % 20, 100} else {100, i % 20};
  Report("sets", |sets|, 20);
  var multisets := set i | 0 <= i < 40 :: if i < 20 then multiset{i % 20} else multiset{i % 20, 100}[100 := 0];
  Report("multisets", |multisets|, 20);
  // Equal maps, which some backends build with different repeated entries
  var m1 := map x | x in {0, 1, 2} :: x / 2 := true;
  var m2 := map x | x in {1, 2, 3} :: x / 2 := true;
  var maps := set i | 0 <= i < 20 :: if i == 10 then m1 else if i == 11 then m2 else map[i := true];
  Report("maps", |maps|, 19);
  var keys := set i | 0 <= i < 20 :: if i == 10 then m1.Keys else if i == 11 then m2.Keys else {i};
  Report("keys of maps", |keys|, 19);
  var tuples := set i | 0 <= i < 60 :: (i % 20, Name(i % 20, i / 20));
  Report("tuples", |tuples|, 20);
  var booleans := multiset(seq(30, i => i % 3 == 0));
  Report("multiset of booleans", booleans[true], 10);
  // In some runtimes, hashing starts at the third distinct tuple, (false, 2)
  var flags := multiset(seq(60, i => (i % 3 == 0, i % 5)));
  Report("multiset of tuples with booleans", flags[(true, 0)] + flags[(false, 2)], 12);
  var big := set i | 0 <= i < 40 :: if i < 20 then Pow2(100) + i % 20 else 2 * Pow2(99) + i % 20;
  Report("big integers", |big|, 20);
  var bytes := set i | 0 <= i < 1000 :: (i % 256) as Byte;
  Report("native integers", |bytes|, 256);
  var chars := set i | 0 <= i < 52 :: ('a' as int + i % 26) as char;
  Report("chars", |chars|, 26);
  var reals := set i | 0 <= i < 40 :: (i % 20) as real / 2.0;
  Report("reals", |reals|, 20);
  // In some runtimes, [] has a hash and the sequences of datatype values after it have none. Most of those occur
  // twice, for a runtime that remembers that a value has no hash.
  var pairs := seq(20, k => [Pair(k, 0)]);
  var mixed := set i | 0 <= i < 40 :: if i == 0 then [] else pairs[i % 20];
  Report("sequences with and without a hash", |mixed|, 21);
  var cells: seq<Cell?> := [null];
  for i := 1 to 20
    invariant |cells| == i
  {
    var c := new Cell();
    cells := cells + [c];
  }
  var objects := set i | 0 <= i < 40 :: cells[i % 20];
  Report("objects and null", |objects|, 20);
  var c: TrCell? := null;
  var t: Tr? := null;
  var nulls := set i | 0 <= i < 30 :: if i % 2 == 0 then c as Tr? else t;
  Report("nulls of a class and a trait", |nulls|, 1);
  nulls := set i | 0 <= i < 30 :: if i % 2 == 0 then t else c as Tr?;
  Report("nulls of a trait and a class", |nulls|, 1);
}

method Report(name: string, actual: int, expected: int) {
  print name, ": ", actual, "\n";
  expect actual == expected;
}

// The nth of 20 distinct strings, built in one of three ways. "Aa", "BB" and "C#" have the same hash in some
// runtimes.
function Name(n: int, way: int): string
  requires 0 <= n < 20
{
  var s := if n == 0 then "Aa" else if n == 1 then "BB" else if n == 2 then "C#" else [('a' as int + n) as char] + "b";
  if way % 3 == 0 then s else if way % 3 == 1 then Copy(s) else s[..1] + s[1..]
}

// A string of 2000 characters that starts with the nth letter
function Long(n: int): string
  requires 0 <= n < 20
{
  seq(2000, i => ('a' as int + (n + i) % 26) as char)
}

// A copy of s, built element by element
function Copy<T>(s: seq<T>): seq<T> {
  seq(|s|, i requires 0 <= i < |s| => s[i])
}

function Pow2(n: nat): int {
  if n == 0 then 1 else 2 * Pow2(n - 1)
}
