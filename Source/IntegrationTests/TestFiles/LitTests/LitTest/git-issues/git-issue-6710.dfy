// RUN: %testDafnyForEachCompiler "%s" -- --type-system-refresh=true --general-newtypes=true

newtype Letter = c: char | 'A' <= c <= 'Z'
newtype Name = s: string | |s| <= 64
newtype Items<T> = set<T>
newtype LetterBase = c: char | 'A' <= c <= 'Z' witness 'Q'
newtype EarlyLetter = c: LetterBase | c <= 'E'

method Main() {
  var letters := new Letter[2];
  print letters[0] as int, "\n";
  var names := new Name[2];
  print |names[0]|, "\n";
  var items := new Items<int>[2];
  print |items[0]|, "\n";
  var early := new EarlyLetter[2];
  print early[0] as int, "\n";
}
