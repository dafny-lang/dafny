// RUN: ! %verify "%s" > "%t"
// RUN: ! %verify --manual-triggers "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"

method M() {
  assert exists z :: z <= 3;
  assert exists z {:trigger} :: z <= 3;
  assert true;
}

method Assign(a: array<int>)
  modifies a
{
  forall i {:trigger} | 1 <= i < a.Length {
    a[i - 1] := 0;
  }
  assert a.Length > 1 ==> a[0] == 0; // needs the quantifier over the index
}

iterator Iter() {
  assert forall z: int {:trigger} :: z <= z + 1; // Dafny selects no triggers in the bodies of iterators
}
