// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"

// The prefix lemma of L must be about A.S, not about the B.S that is in scope where it is resolved

module A {
  datatype S = C(h: int, t: int) {
    function f(): int { 1 }
  }
}

module B {
  import A

  datatype S = C(h: int, t: int) {
    function f(): int { 0 }
  }

  greatest lemma L(s: A.S)
    ensures s.(h := 1).f() == 0 // error
  {
  }

  greatest lemma Good(s: A.S)
    ensures s.(h := 1).f() == 1
  {
  }
}
