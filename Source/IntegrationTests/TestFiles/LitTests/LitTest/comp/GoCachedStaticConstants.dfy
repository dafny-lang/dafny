// RUN: %run --target go "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %baredafny translate go %args "%s"
// RUN: %OutputCheck --file-to-check %S/GoCachedStaticConstants-go/src/GoCachedStaticConstants.go "%s"
// RUN: %OutputCheck --file-to-check %S/GoCachedStaticConstants-go/src/Literals/Literals.go "%S/GoCachedStaticConstants.dfy.literals.check"

// Static constants with a right-hand side are evaluated once, on first access, rather than on every access
// (https://github.com/dafny-lang/dafny/issues/5861).

// CHECK: _sync "sync"
// CHECK: var _cache_Default___Table = _sync.OnceValue\(func\(\) _dafny.Map \{
// CHECK: func \(_static \*CompanionStruct_Default___\) Table\(\) _dafny.Map \{
// CHECK-NEXT: return _cache_Default___Table\(\)

module Literals {
  // Cheap literals are not cached
  const Flag := true
  const Letter := 'x'
  const Small := 42
  newtype Digit = x: int | 0 <= x < 10
  const Seven: Digit := 7
  const Eight: Digit := 8 as Digit
}

const Table := map i | 0 <= i < 10 :: i * i
const Joined := [1, 2] + [3, 4]
const Greeting := "hello"
const Huge := 123456789012345678901234567890
const Ratio := 1.5
const AddSmall := (x: int) => x + Literals.Small
const Derived := Table[3] + |Joined|

class C {
  static const Name := Greeting + " from C"
}

trait T {
  static const Items := [Literals.Small, Derived]
}

datatype D = D1 | D2 {
  static const All := {D1, D2}
}

newtype Byte = x: int | 0 <= x < 256 {
  static const Max: Byte := 255 - 0
}

class Generic<X> {
  // A static constant in a generic class takes type descriptors in Go, so it is not cached
  static const Values := [1, 2, 3]
}

method Main() {
  print Literals.Flag, " ", Literals.Letter, " ", Literals.Small, " ", Literals.Seven, " ", Literals.Eight, "\n";
  print Table, "\n";
  print Joined, " ", Greeting, " ", Huge, " ", Ratio, " ", AddSmall(1), " ", Derived, "\n";
  print C.Name, " ", T.Items, " ", D.All, " ", Byte.Max, " ", Generic<int>.Values, "\n";
  var total := 0;
  for i := 0 to 100 {
    total := total + Table[i % 10] + |Joined|;
  }
  print total, "\n";
}
