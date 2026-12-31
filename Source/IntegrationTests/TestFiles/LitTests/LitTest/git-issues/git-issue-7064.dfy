// RUN: %testDafnyForEachCompiler --refresh-exit-code=0 "%s"

method Main() {
  var r := (var k :| k in {5}; (y: int) => y + k)(1);
  print r, "\n";
}
