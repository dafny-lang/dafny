// RUN: %testDafnyForEachCompiler --refresh-exit-code=0 "%s" -- --general-traits=full --type-system-refresh=true

// A trait value made from a newtype value knows its newtype. Each value that is printed here is also asserted, so the
// verifier and the compiled program must agree. NewtypesInTraitsVerify.dfy has what must not verify.

trait Tr {
  function F(): int
  function G(): int { F() + 1 }
  method M() returns (r: int) ensures r == F() + 10 { r := F() + 10; }
}
newtype Pos extends Tr = x: int | 0 < x witness 1 { function F(): int { 1 } }
newtype Any extends Tr = int { function F(): int { 2 } }

method Main() {
  var a: Any := 5;
  var p: Pos := 5;
  var t: Tr := a;
  var u: Tr := p;
  Dispatch(a, p, t, u);
  TypeTests(a, p, t, u);
  Elements(a, p, t, u);
}

method Dispatch(a: Any, p: Pos, t: Tr, u: Tr)
  requires t == a && u == p
{
  assert a.F() == t.F() == 2 && p.F() == u.F() == 1;
  assert a.G() == t.G() == 3 && p.G() == u.G() == 2;
  print a.F(), t.F(), a.G(), t.G(), " ", p.F(), u.F(), p.G(), u.G(), "\n";
  var m := t.M();
  var n := u.M();
  assert m == 12 && n == 11;
  print m, " ", n, "\n";
}

method TypeTests(a: Any, p: Pos, t: Tr, u: Tr)
  requires t == a && u == p && a as int == p as int == 5
{
  assert t != u && t != p && u != a;
  assert t is Any && !(t is Pos) && u is Pos && !(u is Any);
  print t is Any, " ", t is Pos, " ", u is Pos, " ", u is Any, "\n";
  assert t as Any == a && u as Pos == p;
  print t as Any, " ", u as Pos, " ", (u as Pos) as int + 1, "\n";
}

class Cell { var t: Tr  var p: Pos  constructor (p: Pos) ensures t == this.p == p { this.p := p; t := p; } }

method Elements(a: Any, p: Pos, t: Tr, u: Tr)
  requires t == a && u == p && a as int == p as int == 5
{
  var s: seq<Tr> := [t, u];
  assert s[0] == a && s[1] == p && s[0].F() == 2 && s[1].F() == 1;
  print s[0].F(), s[1].F(), "\n";
  var ps, m := [p, 7], map[p := a];
  assert ps[0] == p && ps[1] == 7 && m[5] == 5 && m[p].F() == 2;
  print ps[0], ps[1], m[5], m[p].F(), "\n";
  var c := new Cell(6);
  assert c.t is Pos && c.t.F() == 1 && c.p == 6;
  c.p, c.t := c.p + 1, t;
  assert c.t is Any && c.t.F() == 2 && c.p == 7;
  print c.p, c.t.F(), "\n";
  var row, mat := new Pos[2](i => 9), new Any[2, 2]((i, j) => 1);
  row[1], mat[1, 1] := 4, 6;
  assert row[0] == 9 && row[1] == 4 && mat[0, 1] == 1 && mat[1, 1] == 6;
  print row[0], row[1], mat[0, 1], mat[1, 1], "\n";
  var next, call := (x: Pos) => x + 1, (x: Tr) => x.F();
  assert next(5) == 6 && call(t) == 2 && call(u) == 1;
  print next(5), call(t), call(u), "\n";
}
