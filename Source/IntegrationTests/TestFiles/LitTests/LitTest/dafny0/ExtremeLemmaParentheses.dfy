// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"

type One = x: int | x == 0

function Id<T>(t: T): T { t }

least predicate Q<T(!new)>(y: T) { exists t: T :: Id(t) != y }

least lemma L(y: One)
  requires (Q<int>(y)) // the prefix lemma must keep the type argument
  ensures false // error
{
}
