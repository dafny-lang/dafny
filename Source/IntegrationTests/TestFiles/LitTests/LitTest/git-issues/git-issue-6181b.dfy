// RUN: %testDafnyForEachResolver --expect-exit-code=2 "%s"

trait Number extends object { }
class Integer extends Number { }

datatype NonVariant<T> = NonVariant(t: T)

method DifferentNonVariantArguments(a: NonVariant<Number>, b: NonVariant<Integer>) returns (r: bool) {
  return a == b; // error
}

datatype P<+X, +Y> = P(x: X, y: Y)
datatype Q<+X, +Y> = Q(x: X, y: Y)

method DifferentTypeConstructors(p: P<Number, Integer>, q: Q<Integer, Number>) returns (r: bool) {
  return p == q; // error
}

method IncomparableArgument(a: (Number, int), b: (Integer, bool)) returns (r: bool) {
  return a == b; // error
}
