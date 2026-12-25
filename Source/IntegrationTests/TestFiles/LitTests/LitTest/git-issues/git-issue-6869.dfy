// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

newtype EarlyBag = m: multiset<int> | true
newtype uint8 = x: int | 0 <= x < 256
newtype LateBag = m: LaterBag | true
newtype LaterBag = m: multiset<int> | true

lemma InRange(u: uint8)
  ensures u as int < 256
{
}

method Unsound() {
  var m: EarlyBag := (multiset{})[3 := 300];
  assert m[3] == 300;
  var u: uint8 := m[3]; // error: 300 is not a uint8
  InRange(u);
  assert false;
}

method OutOfRange(e: EarlyBag, l: LateBag, m: multiset<int>) {
  if
  case true =>
    var u: uint8 := e[3]; // error
  case true =>
    var u: uint8 := l[3]; // error
  case true =>
    var u: uint8 := m[3] as uint8; // error
}

method InBounds(e: EarlyBag, l: LateBag, m: multiset<int>)
  requires e[3] < 256 && l[3] < 256 && m[3] < 256
{
  var u: uint8 := e[3];
  u := l[3];
  u := m[3] as uint8;
  var n: nat := e[3];
  assert n == u as int || e[3] != m[3];
}

type Tiny = u: uint8 | u < 10
type Small = x: int | 0 <= x < 10

method SubsetTypes(e: EarlyBag) {
  if
  case true =>
    var t: Tiny := e[3]; // error (twice): neither a uint8 nor a Tiny
  case e[3] < 256 =>
    var t: Tiny := e[3]; // error: not a Tiny
  case true =>
    var s: Small := e[3]; // error
  case true =>
    var n: nat := e[3];
}

function Branch(e: EarlyBag, u: uint8, b: bool): uint8
  requires e[3] < 256
{
  if b then e[3] else u
}

function BranchOutOfRange(e: EarlyBag, u: uint8, b: bool): uint8 {
  if b then e[3] else u // error
}

method Displays(e: EarlyBag, l: LateBag, u: uint8)
  requires e[3] < 256
{
  var s: seq<uint8> := [e[3], u];
  var t: set<uint8> := {u, e[3]};
  var bad: seq<uint8> := [u, l[3]]; // error
}
