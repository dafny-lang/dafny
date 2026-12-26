// RUN: %testDafnyForEachCompiler --refresh-exit-code=0 "%s"

// The compiled code checks each conjunct of a range once the variables it mentions are enumerated and the conjuncts
// written before it that it may rely on are checked, and it computes a variable's bounds before the conjuncts that
// mention the variable. So next to another bound, a bound is used only if computing it cannot fail, and in place of the
// type's own bound only if it lies in the range of its type.

newtype u8 = x: int | 0 <= x < 0x100
type Pos = x: u8 | 0 < x witness 1
datatype D = Leaf | Node(n: u8)
class C { var n: u8 }
codatatype Stream = Cons(head: u8, tail: Stream)

function Hundred(x: Pos): u8 { 100 / x }

function Six(): int { 6 } by method { print "*"; return 6; }

function From(n: int): Stream { Cons(Checked(n) as u8, From(n + 1)) }

function Checked(x: int): int { 0 } by method { expect x < 5; return 0; }

datatype R = R(x: int) { const c: int := Checked(x) }

method Main() {
  // Neither 100 / k nor n - 1, which is -1 rather than a u8, can bound i where k and n are 0, which only i < k and
  // i < n rule out.
  var a := new int[5];
  var k: u8, n: u8 := 0, 0;
  forall i: u8 | i < k && i < 100 / k && (i as int) < a.Length {
    a[i] := 1;
  }
  forall i: u8 | i < n && n - 1 <= i && (i as int) < a.Length {
    a[i] := 2;
  }
  print a[0], " ", forall i: u8 {:nowarn} | i < n && n - 1 <= i :: i == 3, "\n";

  // Hundred(k) divides by k, which only the type of its parameter keeps nonzero. A first bound is used even where
  // computing it can fail, and computed once, so Six() prints once for the bound and six times for i < Six().
  print forall i: u8 {:nowarn} | i < k && i < Hundred(k) :: i < 100, "\n";
  var ten := 10;
  print |set i: int {:nowarn} | 0 <= i < Six() && i < ten|, "\n";

  // Nor can a conversion out of the range of its type, a destructor that not every constructor has, a field of an
  // object that can be null, or a destructor of a codatatype, where only a conjunct that mentions i rules them out:
  // computing st.tail.tail.head calls Checked(5), which halts.
  var big, leaf, none: C?, st := 300, Leaf, null, From(3);
  print forall i: u8 {:nowarn} | i < 16 && (0 <= big < 16 || i > 16) && i < (big as u8) % 16 :: i < 16, " ",
    forall i: u8 {:nowarn} | i < 10 && (leaf.Node? || i > 10) && i < leaf.n :: i < 10, " ",
    forall i: u8 {:nowarn} | i < 10 && (none != null || i > 10) && i < none.n :: i < 10, " ",
    forall i: u8 {:nowarn} | i < 10 && (st.head > 5 || i > 10) && i < st.tail.tail.head :: i < 10, "\n";

  // A conjunct waits for the ones written before it that mention one of its variables, like 10 / i for j < i and
  // i != 0, unless it cannot fail. So d[i] != 0 does not wait for 0 <= j, and comes before j's bound 100 / d[i], and one
  // that mentions no bound variable, like t[0] < |d| or zero != 0, comes before every range. Reading the constant r.c,
  // whose initializer can halt, waits for j < 5 - r.x, and 0 <= j < 3 is still checked next to the term true, since Go
  // rejects a variable that the code does not use.
  var d, t, rs := [2, 0, 5], [5], {R(1), R(10)};
  var pairs := set i: int, j: int {:nowarn} | 0 <= i < 3 && 0 <= j < i && 10 / i > 0 :: (i, j);
  var guarded := set i: int, j: int {:nowarn} | 0 <= i < |d| && 0 <= j && d[i] != 0 && j < 100 / d[i] :: (i, j);
  var below := set i: int {:nowarn} | 0 <= i && t[0] < |d| && i < d[t[0]];
  print |pairs|, " ", |guarded|, " ", |below|, " ",
    forall i: int, j: int {:nowarn} | 0 <= i < 3 && i != 0 && 0 <= j < 10 / i :: j < 10, " ",
    forall i: int, j: int {:nowarn} :: 0 <= i < 3 && i != 0 && 0 <= j < 10 / i ==> j < 10, " ",
    forall r: R, j: int {:nowarn} | r in rs && 0 <= j < 3 && j < 5 - r.x && r.c == 0 :: j < 4, " ",
    forall j: int {:nowarn} | 0 <= j < 3 :: true, " ";
  var b := new int[3, 10];
  forall i, j | 0 <= i < 3 && i != 0 && 0 <= j < 10 / i {
    b[i, j] := 1;
  }
  var x: int, y: int :| 0 <= x < 3 && x != 0 && 0 <= y < 10 / x && y * y == 16;
  var zero := 0;
  forall i: int | zero != 0 && 0 <= i < 3 / zero {
    b[0, i] := 2;
  }
  print b[2, 4], " ", x, " ", y, " ", b[0, 0], " ", forall i: int {:nowarn} | zero != 0 && 0 <= i < 3 / zero :: i < 10, "\n";
}
