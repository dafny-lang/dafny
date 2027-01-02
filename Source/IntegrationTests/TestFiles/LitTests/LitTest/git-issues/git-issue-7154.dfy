// RUN: %testDafnyForEachResolver --expect-exit-code=2 "%s"

function F(x: nat): nat
  ensures false
{
  L(x);
  0
}

lemma L(x: nat)
  ensures false
  decreases F(x) // error: mutually recursive
{
  var _ := F(x);
}

twostate function TF(x: nat): nat
  ensures false
{
  TL(x);
  0
}

twostate lemma TL(x: nat)
  ensures false
  decreases TF(x) // error: mutually recursive
{
  var _ := TF(x);
}

lemma Self(x: nat)
  decreases (assert true by { Self(x); } 0) // error: mutually recursive
{
}

lemma Valid(x: nat)
  decreases x
{
  if x > 0 {
    Valid(x - 1);
  }
}

function Helper(x: nat): nat {
  x
}

lemma ValidWithHelper(x: nat)
  decreases Helper(x)
{
  if x > 0 {
    ValidWithHelper(x - 1);
  }
}
