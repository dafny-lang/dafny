// RUN: %testDafnyForEachCompiler "%s"

// A bound or a condition may be defined only where an earlier condition on a later variable holds.

type Odd = x: int | 0 <= x < 50 && x % 2 == 1 witness 1

method Main() {
  // There is an odd number below 3, but none below 1, and then 100 / (k - 1) is not defined.
  Ranges(3);
  Ranges(1);
  SuchThat();
  Collections([{1, 2}], [multiset{1, 1}], [[3, 3, 4]], [map[5 := 6]], [7]);
  Collections([], [], [], [], []);
  EarlyConditions([2]);
  EarlyConditions([]);
  Nested([[2]], 0);
  Nested([[]], 0);
  Nested([], 0);
}

method Ranges(k: int)
  requires k == 1 || k == 3
{
  var s := set i: nat, j: Odd | j < k && i < 100 / (k - 1) :: (i, j);
  var m := map i: nat, j: Odd | j < k && i < 100 / (k - 1) :: (i, j) := i + j;
  // The bound of i comes from that of j, which needs a value for o.
  var c := set i: nat, j: nat, o: Odd {:nowarn} | i < j && o < k && j < 10 / (k - 1) :: i;
  // The values of i include k - 1, but there is no j above that.
  var d := set i: nat, x: nat, j: nat {:nowarn} | i < j && j < k && x < 4 / (k - 1 - i) :: (i, x);
  print |s|, " ", |m|, " ", |c|, " ", |d|, " ";
  match k {
    case _ =>
      // Some compilers copy the body of a case, together with the bounds in it.
      var b := set i: int, j: Odd | j < k && -10 / (k - 1) <= i < 10 / (k - 1) :: (i, j);
      print |b|, " ";
  }
  print exists i: nat, j: Odd {:nowarn} :: j < k && i < 100 / (k - 1) && i + j == 50, " ";
  print forall i: int, j: Odd {:nowarn} :: j < k && -100 / (k - 1) <= i < 100 / (k - 1) ==> i + j < 50, " ";
  var a := new int[50, 50]((_, _) => 0);
  forall i: nat, j: Odd | j < k && i < 100 / (k - 1) {
    a[i, j] := 1;
  }
  print a[49, 1], "\n";
}

predicate SumIsTen(i: int, j: int, o: int) {
  i + j == 10 && o == 1
}

predicate Below(o: int, i: int) {
  o < i
}

// The search tries i == 0 first. There is no odd number below that, and 100 / i is not defined.
method SuchThat() {
  var one: Odd := 1;
  assert SumIsTen(2, 8, one);
  var i: int, j: int, o: Odd :| 0 <= i < 3 && Below(o, i) && 0 <= j < 100 / i && SumIsTen(i, j, o);
  print i, " ", j, " ", o, "\n";
}

method Collections(s: seq<set<int>>, u: seq<multiset<int>>, q: seq<seq<int>>, m: seq<map<int, int>>, e: seq<int>) {
  match s {
    case _ =>
      var c0 := set x, o: Odd | o <= |s| && x in s[0] :: (x, o);
      var c1 := set x, o: Odd | o <= |s| && x <= s[0] :: (x, o);
      var c2 := set x, o: Odd | o <= |u| && x in u[0] :: (x, o);
      var c3 := set x, o: Odd | o <= |q| && x in q[0] :: (x, o);
      var c4 := set x, o: Odd | o <= |m| && x in m[0] :: (x, o);
      var c5 := set x, o: Odd | o <= |e| && x == e[0] :: (x, o);
      print |c0|, " ", |c1|, " ", |c2|, " ", |c3|, " ", |c4|, " ", |c5|, "\n";
  }
}

function Squares(q: seq<int>): seq<int>
  requires |q| < 100
{
  [0, 1, 4]
}

method EarlyConditions(q: seq<int>)
  requires |q| < 100
{
  // The last condition mentions only i, but it is defined only if there is a value for o.
  var s := set i: int, o: Odd | 0 <= i < 3 && o <= |q| && q[0] % (i + 1) == 0 :: (i, o);
  // The values of j are not known until j is enumerated, so the condition on i has to wait.
  var w := set i: int, j: int | 0 <= i < 3 && j * j < |q| && 1 / |q| != i && j in Squares(q) :: (i, j);
  // The values of j come from the last condition.
  var r := set i: nat, j: int | j * j < |q| && i < 10 / |q| && 0 <= j < 3 :: (i, j);
  // The bound of x is always defined. The one of z is not, so it cannot be used to test the condition on z first.
  var t := set x: nat, z: int | z * z < |q| && z in [q[0] / 3] && x < 9 * |q| / (|q| + 1) :: (x, z);
  print |s|, " ", |w|, " ", |r|, " ", |t|, " ";
  // Whether there is a value for j cannot be tested before the bound of j, and nor can the condition after it.
  print exists i: int, j: int {:nowarn} :: 0 <= i < 3 && j * j < |q| && 1 / |q| != i && j in Squares(q), "\n";
}

// The bound of x needs a value for y, and the values of y are defined only if k < |q|.
method Nested(q: seq<seq<int>>, k: nat) {
  print exists x: int, y: int {:nowarn} :: k < |q| && y in q[k] && 0 <= x < 10 / |q[k]| && x == y, "\n";
}
