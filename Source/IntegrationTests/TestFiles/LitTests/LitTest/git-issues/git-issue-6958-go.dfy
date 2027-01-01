// RUN: %run --target go "%s" --input %S/Inputs/git-issue-6958-rep.go --input %S/Inputs/git-issue-6958-ext.go > "%t"
// RUN: %diff "%s.expect" "%t"

// Uses of these types keep their extern names, under which the Go code in Inputs declares them: Dafny emits no Go
// code for a {:compile false} module or the module it replaces, and an {:extern} module's Go file replaces Dafny's.
// Stream's extern name is capitalized, as Go does not export lowercase names, and Dafny would declare it as String_;
// Up's co-recursive call uses Stream's lazy constructor.
replaceable module Rep {
  newtype {:extern "small"} Small = x: int | x < 10 witness 8
}

module {:compile false} RepGo replaces Rep { }

module {:extern "Ext"} Ext {
  codatatype {:extern "String"} Stream = More(head: int, tail: Stream)
}

function Up(n: int): Ext.Stream { Ext.More(n, Up(n + 1)) }

method Init<X(0)>() {
  var x: X := *;
  print x, " ";
}

method Main() {
  Init<Rep.Small>();
  print Up(3).head, "\n";
}
