// RUN: %testDafnyForEachCompiler "%s" -- --type-system-refresh=true --general-newtypes=true

type S = x: int | x >= 0 witness 5
type T = s: S | s != 5
newtype NS = x: int | x >= 0 witness 5
newtype NT = s: NS | s != 5
newtype Byte = x: int | 0 <= x < 256 witness 5
type ByteT = b: Byte | b != 5
newtype Letter = c: char | 'A' <= c <= 'Z' witness 'Q'
newtype NotQ = c: Letter | c != 'Q'
newtype Ints = s: seq<int> | true witness [5]
newtype NoInts = s: Ints | s == []
newtype Short<X> = s: seq<X> | |s| <= 5
type NoShort = s: Short<int> | |s| == 0
type IntShort = Short<int>
newtype NoIntShort = s: IntShort | |s| == 0

class C {
  var nt: NT
  var byteT: ByteT
  var notQ: NotQ
  var noInts: NoInts
  var noShort: NoShort
  var noIntShort: NoIntShort
  constructor () {}
}

method Main() {
  var a := new T[1];
  assert a[0] != 5;
  print a[0], "\n";
  var c := new C();
  print c.nt, " ", c.byteT, " ", c.notQ as int, " ", |c.noInts|, " ", |c.noShort|, " ", |c.noIntShort|, "\n";
}
