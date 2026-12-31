// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// A refining module can make an inherited call recursive, by giving a body to a body-less
// callee. The refined module did not check the termination of that call, so the refining module must.

abstract module A {
  function Base(): nat
    ensures Base() > 1
  function G(n: nat): nat { if n == 0 then 0 else Base() + G(n - 1) }
}

module B refines A {
  function Base(): nat { G(1) + 2 } // Base() == G(1) + 2 == Base() + 2
}

abstract module LemmaA {
  lemma Base()
    ensures false
  lemma L(n: nat)
    ensures false
  {
    Base();
  }
}

module LemmaB refines LemmaA {
  lemma Base()
    ensures false
  {
    L(1);
  }
}
