// RUN: %testDafnyForEachCompiler "%s"

method Main() {
  var a: bv8 := 3;
  var b: bv8 := 5;
  for i := (a | b) as int downto 0 {
    print i, "\n";
  }
}
