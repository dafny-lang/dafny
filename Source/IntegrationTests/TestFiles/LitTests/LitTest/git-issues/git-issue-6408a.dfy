// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

method DifferentElements() {
  assert {3, 2, 1} == {1, 2, 4};
}

method DifferentMultiplicities() {
  assert multiset{1, 1, 2} == multiset{1, 2, 2};
}
