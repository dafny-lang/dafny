// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

newtype NonEmpty = s: seq<nat> | |s| > 0 witness [0]

function SeqConstruction(n: nat): NonEmpty { seq(n, i => i) }  // error: n may be 0

function SeqConstructionOk(n: nat): NonEmpty
  requires n > 0
{ seq(n, i => i) }

newtype Sorted = s: seq<int> | forall i, j :: 0 <= i < j < |s| ==> s[i] <= s[j] witness []

function SeqUpdate(s: Sorted): Sorted
  requires |s| >= 2
{ s[0 := 999] }  // error: may break the order

newtype SmallMap = m: map<int, int> | |m| <= 1 witness map[]

function MapUpdate(m: SmallMap, k: int): SmallMap { m[k := 0] }  // error: k may be a new key

newtype SmallMultiset = m: multiset<int> | m[0] <= 1 witness multiset{}

function MultisetUpdate(m: SmallMultiset): SmallMultiset { m[0 := 5] }  // error: 0 occurs 5 times

newtype TrueBool = b: bool | b witness true

ghost function DecreasesTo(): TrueBool { 1 decreases to 2 }  // error: the value is false

ghost function DecreasesToOk(): TrueBool { 2 decreases to 1 }

class Cell { var data: int }

twostate function Unchanged(c: Cell): TrueBool reads c { unchanged(c) }  // error: c may have changed

twostate function UnchangedOk(c: Cell): TrueBool reads c
  requires unchanged(c)
{ unchanged(c) }
