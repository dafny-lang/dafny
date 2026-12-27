// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s" -- --show-proof-obligation-expressions

class C<X> { var x: int }
class D { }
type S = o: object | o is D witness *

method Assign(c: C<int>) returns (s: S) {
  s := c; // error
}

method Cast(c: C<int>) returns (s: S) {
  print c is S;
  s := c as S; // error
}

method Frame(c: C<int>, s: S)
  modifies s
{
  c.x := 0; // error
}
