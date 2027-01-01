// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"

opaque predicate O(x: int) { x > 5 }

newtype N = x: int | O(x) ghost witness (reveal O(); 6)
newtype WrongWitness = x: int | O(x) ghost witness (reveal O(); 5) // error

type S = x: int | O(x) witness *
datatype D = D(x: S := (reveal O(); 6), y: int := (hide *; 7))
datatype WrongDefault = WrongDefault(x: S := (reveal O(); 5)) // error

class {:test (reveal O(); 6)} InAttribute { }
