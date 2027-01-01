// NONUNIFORM: tests a check that only the Java backend makes
// RUN: %run --target java --allow-deprecation --unicode-char=false "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// Generic code prints a sequence of a trait that was updated after its conversion from a sequence of a class.

trait P extends object { }
class A extends P { constructor() { } }
class B extends P { constructor() { } }

method Print<T>(s: seq<T>) {
  print s, "\n";
}

method Main() {
  var a := new A();
  var b := new B();
  var t: seq<P> := [a, a];
  Print(t[0 := b]);
  Print("text");
}
