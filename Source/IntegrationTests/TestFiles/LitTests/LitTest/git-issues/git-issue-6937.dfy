// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s" -- --show-proof-obligation-expressions

trait T extends object { }
class C<X> extends T { var x: int }
class D { }
type S = o: object | o is D witness *
type TS = t: T | true witness *
type OQ = o: object? | true witness *

method Assign(o: object) returns (s: S) {
  s := o; // error
}

method Cast(c: C<int>) returns (s: S) {
  print c is S;
  s := c as S; // error
}

method CastBack(s: S) returns (d: D) {
  d := s as D;
}

method Comprehension(cs: set<C<int>>) returns (ts: set<TS>, qs: set<OQ>) {
  ts := set t: TS | t in cs;
  qs := set q: OQ | q in cs;
}

method Frame(c: C<int>, s: S, t: TS, q: OQ)
  modifies s, t, q
{
  c.x := 0; // error
}
