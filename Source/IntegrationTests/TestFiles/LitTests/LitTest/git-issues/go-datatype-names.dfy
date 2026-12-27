// RUN: %testDafnyForEachCompiler "%s"

codatatype stream = More(head: int, tail: stream)

function Up(n: int): stream { More(n, Up(n + 1)) }

module M {
  datatype {:extern "color"} Color = Red | Green(x: int)
  newtype {:extern "small"} Small = x: int | 0 <= x < 100 witness 7
  type {:extern "big"} Big = x: int | x > 100 witness 101
}

// Dafny avoids this name in Go
datatype Default = Default(x: int, y: int)

datatype {:extern "local"} Local = Local(x: int)

trait t { function F(): int { 7 } }
class C extends t { constructor () {} }

method Init<X(0)>() {
  var x: X := *;
  print x, " ";
}

method Main() {
  print Up(3).tail.head, "\n";
  print M.Green(4), " ", Default(5, 6), " ", Local(7), "\n";
  var x: t := new C();
  print x.F(), "\n";
  Init<M.Color>();
  Init<M.Small>();
  Init<M.Big>();
  print "\n";
}
