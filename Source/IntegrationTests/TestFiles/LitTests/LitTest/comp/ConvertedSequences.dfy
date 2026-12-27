// RUN: %testDafnyForEachCompiler "%s"

// The elements of a sequence of a class that was converted to a sequence of a trait can be combined with other instances
// of the trait.

trait P extends object { method Print() }
class A extends P { constructor() { } method Print() { print "A"; } }
class B extends P { constructor() { } method Print() { print "B"; } }

method PrintAll(s: seq<P>) {
  for i := 0 to |s| {
    s[i].Print();
  }
  print "\n";
}

method Main() {
  var a := new A();
  var b := new B();
  var s: seq<A> := [a, a];
  var t: seq<P> := s;
  var bs: seq<P> := [b];
  var concatenation := t + bs + t + bs;
  PrintAll(concatenation);
  PrintAll(concatenation[1..]);
  PrintAll(concatenation[0 := b]);
  var update := t[0 := b];
  PrintAll(update);
  PrintAll(update[..1]);
  PrintAll(t + update);
  PrintAll(t);
}
