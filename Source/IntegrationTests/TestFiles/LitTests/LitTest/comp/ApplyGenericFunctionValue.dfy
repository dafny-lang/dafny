// RUN: %testDafnyForEachCompiler "%s"

class C {
  static function G<T>(x: T): int { 3 }
}

method Main() {
  print (C.G<int>)(0), "\n";
}
