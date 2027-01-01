// RUN: %exits-with 2 %verify "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

class C {
  ghost var g: int
}

lemma One() returns (r: int) ensures r == 1 { r := 1; }

method M(c: C) modifies c {
  assert c.g == 1 by { c.g := One(); } // error: heap update in a by block
  c.g := One();
}
