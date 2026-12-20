// RUN: %testDafnyForEachCompiler "%s" -- --type-system-refresh=true --general-newtypes=true

newtype Letter = c: char | 'A' <= c <= 'Z'
newtype Uppercase = Letter
newtype Name = s: string | |s| <= 64
newtype Items<T> = set<T>

method Main() {
  var letters := new Letter[2];
  assert 'A' <= letters[0] <= 'Z';
  print letters[0] as int, "\n";

  var uppercase := new Uppercase[2];
  print uppercase[1] as int, "\n";

  var names := new Name[2];
  assert |names[0]| <= 64;
  print |names[0]|, "\n";

  var items := new Items<int>[2];
  print |items[1]|, "\n";
}
