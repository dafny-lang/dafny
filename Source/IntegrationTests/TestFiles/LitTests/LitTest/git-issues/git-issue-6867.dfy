// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"

class Object {}

ghost function K(n: nat, o: Object): set<Object> { if n == 0 then {} else {o} }

lemma L(n: nat, o: Object)
  ensures ((x: int) reads K(n, o) => 0).reads(0) == K(n, o)
  ensures {} in (map b: bool {:nowarn} | true :: K(n, o) := 0) <==> K(n, o) == {}
{
}

lemma Bad(o: Object)
  ensures false // error
{
  forall m: nat { L(m, o); }
  assert K(0, o) == {};
  assert K(1, o) == {o};
}
