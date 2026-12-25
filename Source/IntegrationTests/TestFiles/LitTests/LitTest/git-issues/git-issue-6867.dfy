// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"

class Object {}

ghost function K(n: nat, o: Object): set<Object> {
  if n == 0 then {} else {o}
}

lemma Reads(n: nat, o: Object)
  ensures ((x: int) reads K(n, o) => 0).reads(0) == K(n, o)
{
}

lemma ForallCall(o: Object)
  ensures false // error
{
  forall m: nat {
    Reads(m, o);
  }
  assert K(0, o) == {};
  assert K(1, o) == {o};
}

lemma TwoCalls(o: Object)
  ensures false // error
{
  Reads(0, o);
  Reads(1, o);
  assert K(0, o) == {};
  assert K(1, o) == {o};
}

lemma ForallCallInstance(o: Object)
  ensures ((x: int) reads K(1, o) => 0).reads(0) == {o}
{
  forall m: nat {
    Reads(m, o);
  }
  assert ((x: int) reads K(1, o) => 0).reads(0) == K(1, o);
}
