// RUN: %exits-with 4 %verify --manual-lemma-induction "%s" > "%t"
// RUN: %exits-with 4 %verify "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"

// This file tests the induction options

datatype List = Nil | Cons(int, List)

ghost function Append(xs: List, ys: List): List
{
  match xs
  case Nil => ys
  case Cons(x, tail) => Cons(x, Append(tail, ys))
}

lemma LemmaOnly(xs: List)
  ensures Append(xs, Nil) == xs
{  // error with --manual-lemma-induction
}

method QuantifierOnly() {
  assert forall xs :: Append(xs, Nil) == xs;  // error in both runs
}

lemma LemmaPostcondition()
  ensures forall xs :: Append(xs, Nil) == xs
{  // error in both runs
}

lemma AssertInLemma()
{
  assert forall xs :: Append(xs, Nil) == xs;  // error in both runs
}

lemma {:induction} AttributeOnLemma(xs: List)
  ensures Append(xs, Nil) == xs
{
}

method AttributeOnQuantifier() {
  assert forall xs {:induction} :: Append(xs, Nil) == xs;
}
