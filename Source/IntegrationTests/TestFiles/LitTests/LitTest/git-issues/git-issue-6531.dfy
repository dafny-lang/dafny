// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// Both lemmas were once provable, as the equality axiom of a single-constructor datatype also applied to the values of
// other datatypes. With `assert` in place of `var _ :=`, Z3 4.16.0 didn't prove them.

trait T {}
datatype Unit extends T = U
datatype Wrapper extends T = W(n: int)
datatype Other extends T = X | Y

predicate P(t: T) {
  t is Unit ==> t as Unit == U
}

lemma NoParameters()
  ensures false // error
{
  var _ := P(X);
}

predicate Q(t: T) {
  t is Wrapper ==> t as Wrapper == W((t as Wrapper).n)
}

lemma OneParameter()
  ensures false // error
{
  var _ := Q(X);
}
