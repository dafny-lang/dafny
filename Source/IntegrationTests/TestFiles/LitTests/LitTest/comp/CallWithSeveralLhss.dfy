// RUN: %testDafnyForEachCompiler "%s"

// In "x, E := M();", the left-hand side E denotes the location it denotes before the call,
// even if E mentions x, which is assigned by the same statement

class C {
  var f: int
}

method Pick<T>(t: T, n: int) returns (r: T, m: int) ensures r == t && m == n {
  r, m := t, n;
}

method Main() {
  var c, d := new C, new C;
  var o := c;
  o, o.f := Pick(d, 5);
  assert c.f == 5;

  var a, b := new int[1], new int[1];
  var x := a;
  x, x[0] := Pick(b, 7);
  assert a[0] == 7;

  var arr := new int[3];
  var i := 0;
  i, arr[i] := Pick(2, 9);
  assert arr[0] == 9;

  var m, n := new int[1, 1], new int[1, 1];
  var y := m;
  y, y[0, 0] := Pick(n, 3);
  assert m[0, 0] == 3;

  print c.f, " ", a[0], " ", arr[0], " ", m[0, 0], "\n";
}
