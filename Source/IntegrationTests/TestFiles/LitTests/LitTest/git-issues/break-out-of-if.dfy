// RUN: %testDafnyForEachCompiler "%s"

method If(n: int) returns (r: int) {
  r := 0;
  label A: label B: if n < 10 {
    r := 1;
    if n < 5 { break A; }
    for i := 0 to 3 {
      if i == 1 { break B; }
    }
    r := 2;
  }
}

method Alternative(n: int) returns (r: int) {
  r := 0;
  label L: if
  case n < 10 =>
    r := 1;
    if n < 5 { break L; }
    r := 2;
  case n >= 10 =>
}

method NoBreak(n: int) returns (r: int) {
  label L: if n < 5 {
    return 1;
  } else {
    return 2;
  }
}

method Main() {
  for n := 4 to 11 {
    var a := If(n);
    var b := Alternative(n);
    var c := NoBreak(n);
    print a, b, c, " ";
  }
  print "\n";
}
