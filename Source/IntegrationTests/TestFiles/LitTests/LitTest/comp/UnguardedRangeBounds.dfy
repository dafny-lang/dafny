// RUN: %testDafnyForEachCompiler --refresh-exit-code=0 "%s"

// The compiled code checks each conjunct of a range once the variables it mentions are enumerated and the conjuncts
// written before it that it may rely on are checked.

function Checked(x: int): int { 0 } by method { expect x < 5; return 0; }

datatype R = R(x: int) { const c: int := Checked(x) }

method Main() {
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
