// RUN: %exits-with 4 %verify --type-system-refresh=false --general-newtypes=false "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// The old resolver is used because only it lets a function body reveal a labeled precondition.

class C {
  var x: int
}

twostate lemma RevealInOld(c: C)
  requires L: c.x == 1
  ensures old(c.x) == 1  // error: the revealed L speaks about the current state
{
  var y := old(reveal L; c.x);
}

twostate function RevealInOldInFunction(c: C): int
  requires L: c.x == 1
  reads c
  ensures old(c.x) == 1  // error: the revealed L speaks about the current state
{
  old(reveal L; c.x)
}
