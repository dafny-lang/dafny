// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

least predicate Even(n: int) {
  n == 0 || (n >= 2 && Even(n - 2))
}

trait T {
  least predicate P(n: int)

  // This precondition is equivalent to Even(n), but in the prefix lemma it is weaker than Even#[_k](n)
  least lemma Requires(n: int)
    requires n == 0 || (n >= 2 && Even(n - 2))
    ensures n % 2 == 1

  least lemma Decreases(n: nat)
    requires Even(n)
    ensures n % 2 == 1

  least lemma Good(n: int)
    requires P(n)
    ensures n % 2 == 0
}

class C extends T {
  least predicate P(n: int) {
    n == 0 || P(n - 2)
  }

  least lemma Requires(n: int) // error (x2): precondition of the prefix lemma is stronger than in the trait
    requires Even(n)
    ensures n % 2 == 1
  {
    var t: T := this;
    t.Requires(n);
  }

  least lemma Decreases(n: nat) // error: decreases clause of the prefix lemma is larger than in the trait
    requires Even(n)
    ensures n % 2 == 1
    decreases n + 1
  {
    var t: T := this;
    t.Decreases#[_k](n);
  }

  least lemma Good(n: int)
    requires P(n)
    ensures n % 2 == 0
    decreases 0 // fine, since there is no recursion through the trait
  {
    if n != 0 {
      Good(n - 2);
    }
  }
}
