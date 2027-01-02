// RUN: %testDafnyForEachCompiler --refresh-exit-code=0 "%s"

// Compiled comprehensions, quantifiers, assign-such-that statements, let-such-that expressions, binding guards and
// forall statements loop over the values that the bounds of their ranges allow. These ranges also have conjuncts that
// the bounds don't imply, bounds that depend on each other or are statement expressions, and bound variables that only
// the bounds mention.

function F(x: int): int { x }

const a := [3, 1, 4, 1, 5, 9, 2, 6]
const s := {5, 3, 8}
const m := map[1 := 10, 2 := 20, 3 := 30]
const sorted := [1, 2, 2, 5, 7]

method Main() {
  Comprehensions();
  Quantifiers();
  SuchThat();
  ForallStatements();
  print "done\n";
}

method Comprehensions() {
  expect (set i | 0 <= i < |a| :: a[i]) == {1, 2, 3, 4, 5, 6, 9};
  expect (set i | 0 <= i < (assert |a| == 8; |a|) :: a[i]) == {1, 2, 3, 4, 5, 6, 9};
  expect (set i | 0 <= i < |a| && a[i] > 3 :: i) == {2, 4, 5, 7};
  expect (set i | 0 <= i < |a| && i < 3 :: a[i]) == {1, 3, 4};
  expect (set i | 2 <= i <= 5 :: F(i)) == {2, 3, 4, 5};
  expect (set i | 3 < i < 7 :: F(i)) == {4, 5, 6};
  expect (set i | i >= 1 && 4 > i :: F(i)) == {1, 2, 3};
  expect (set i | 7 >= i && i > 4 :: F(i)) == {5, 6, 7};
  expect (set i | 0 <= i < 10 && 2 <= i :: F(i)) == {2, 3, 4, 5, 6, 7, 8, 9};
  expect (set i | 0 <= i + 1 < 5 :: F(i)) == {-1, 0, 1, 2, 3};
  expect (set i: nat | i < 3 :: F(i)) == {0, 1, 2};
  expect (set i, j | 0 <= i < 4 && i < j < 4 :: 10 * F(i) + F(j)) == {1, 2, 3, 12, 13, 23};
  expect (set i, j | 0 <= i < j && 2 <= j < 4 :: 10 * F(i) + F(j)) == {2, 3, 12, 13, 23};
  expect (set x | x in a :: F(x)) == {1, 2, 3, 4, 5, 6, 9};
  expect (set x | x in a && x in s) == {3, 5};
  expect (set x | x in s && x in a) == {3, 5};
  expect (set k | k in m) == {1, 2, 3};
  expect |set i, j {:trigger F(i), F(j)} | 0 <= i < 2 && 0 <= j < 2 :: F(i)| == 2;

  expect (map i | 0 <= i < 3 :: 2 * F(i)) == map[0 := 0, 1 := 2, 2 := 4];
  expect (map k | k in m && k != 2 :: m[k]) == map[1 := 10, 3 := 30];
}

method Quantifiers() {
  expect forall i | 0 <= i < |sorted| - 1 :: sorted[i] <= sorted[i + 1];
  expect forall i, j | 0 <= i < j < |sorted| :: sorted[i] <= sorted[j];
  expect forall i, j | 1 <= j < |sorted| && 0 <= i < j :: sorted[i] <= sorted[j];
  expect !(forall i, j | 0 <= i < j < |a| :: a[i] <= a[j]);
  expect exists i, j | 0 <= i < j < |a| :: a[i] == a[j];
  expect !(exists i, j | 0 <= i < j < 4 :: F(i) == F(j));
  expect !(exists i, j | 2 <= j < 4 && 0 <= i < j :: F(i) + F(j) == 6);
  expect exists x | x in a :: F(x) == 9;
  expect !(exists x | x in a && x in s :: F(x) == 9);
  expect forall k | k in m :: m[k] == 10 * k;
  expect exists i {:trigger F(i)} | 0 <= i < |a| :: true;
}

method SuchThat() {
  assert a[5] in a && a[5] > 6;
  var y :| y in a && y > 6;
  expect y == 9;
  assert F(3) == 3;
  var k :| 0 <= k < 5 && F(k) == 3;
  expect k == 3;
  assert 8 in s;
  var z := var x :| x in s && x > 6; F(x);
  expect z == 8;
  if x :| x in a && x > 6 {
    expect x == 9;
  } else {
    expect false;
  }
}

method ForallStatements() {
  var arr := new int[5];
  forall i | 0 <= i < arr.Length {
    arr[i] := 2 * i;
  }
  expect arr[..] == [0, 2, 4, 6, 8];
  var grid := new int[3, 3];
  forall i, j | 1 <= j < 3 && 0 <= i < j {
    grid[i, j] := 1;
  }
  expect (set i, j | 0 <= i < 3 && 0 <= j < 3 && grid[i, j] == 1 :: 10 * F(i) + F(j)) == {1, 2, 12};
}
