// RUN: %testDafnyForEachCompiler "%s" -- --type-system-refresh=true --general-newtypes=true

newtype Short<T> = s: seq<T> | |s| <= 5
type CharShort = Short<char>
type SubCharShort = s: Short<char> | |s| <= 4
newtype Shorter = s: SubCharShort | |s| <= 3
type ShortSeq<X> = Short<seq<X>>

method Main() {
  var s := "ab";
  print s as CharShort, " ", s as SubCharShort, " ", s as Shorter, "\n";
  print [s] as ShortSeq<char>, "\n";
}
