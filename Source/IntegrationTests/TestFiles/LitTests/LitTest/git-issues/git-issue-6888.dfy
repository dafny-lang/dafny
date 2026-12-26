// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"

iterator Empty()
  ensures false // error
{
}
