// RUN: %testDafnyForEachCompiler --refresh-exit-code=0 "%s"

// Ranges over native newtypes, bounded by variables rather than literals, in the forms that NativeNewtypeRanges.dfy
// leaves out because C++ does not compile them, such as map comprehensions and comprehensions over subset types.

newtype u64 = x: int | 0 <= x < 0x1_0000_0000_0000_0000
type Small = x: u64 | x < 10
type Big = x: u64 | x < 0x1_0000_0000_0000
type uint32 = x: int | 0 <= x < 0x1_0000_0000

const TWO_TO_THE_64: int := 0x1_0000_0000_0000_0000
newtype uint64 = x: int | 0 <= x < TWO_TO_THE_64

datatype R = R(lo: u64, hi: u64)

method Main() {
  var n: u64 := 4;
  var m := map i: u64 | 0 <= i < n :: i * 2;
  print |m|, " ", m[3], "\n";

  print exists i: u64 {:nowarn} | 0 <= i < n :: i * i == 10, "\n";

  var arr := new u64[5];
  forall i: u64 | 0 <= i < n {
    arr[i] := i * 2;
  }
  var x: u64 :| 0 <= x < n && x * x == 9;
  print arr[3], " ", x, "\n";

  // A type bounded by a named constant, like the standard library's.
  var count: uint64 := 4;
  var u := set i: uint64 {:nowarn} | 0 <= i < count;
  print |u|, "\n";

  // A subset type's own bound, next to a bound of its base type and next to one of its own type.
  var wide: u64 := 0x100_0000_0000;
  var below := set i: Small {:nowarn} | i < wide;
  var limit: Big := 4;
  var within := set i: Big {:nowarn} | i < limit;
  print |below|, " ", |within|, "\n";

  // A subset type of int, bounded by the length of a sequence, and a native type, bounded by its conversion.
  var s := [10, 20, 30, 40, 50];
  var elements := set i: uint32 {:nowarn} | i < |s| :: s[i];
  var indices := set i: u64 {:nowarn} | i < |s| as u64;
  print |elements|, " ", |indices|, "\n";

  // Bounds that a datatype's destructors give.
  var r := R(2, 5);
  var fromRecord := set i: u64 {:nowarn} | r.lo <= i < r.hi;
  print |fromRecord|, "\n";

  // Bounds that characters and strings give, which the compiled code computes rather than the compiler.
  var sliced := set i: int {:nowarn} | 0 <= i < |"abc"[1..]|;
  var prefixed := set i: int {:nowarn} | 0 <= i < |"abc"[..2]|;
  var escaped := set i: int {:nowarn} | '\0' as int <= i < 3;
  print |sliced|, " ", |prefixed|, " ", |escaped|, "\n";
}
