// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"


// Check that using a reveal statement to prove the well-definedness of a function
// in a lower SCC does not cause a soundness problem

ghost function A(): int
  ensures A() == 5 // error: this result value is not what the postcondition specification says
{
  reveal B();  // This isn't a decreases failure, since reveal just adjusts fuel values; it doesn't mention B
  6
}

ghost function {:opaque} B(): int
  ensures B() == 5
{
  A()
}

