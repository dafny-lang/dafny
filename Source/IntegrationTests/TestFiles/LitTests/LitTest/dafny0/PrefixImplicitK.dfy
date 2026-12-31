// RUN: %exits-with 2 %verify "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

greatest predicate Q[nat](n: int) { n >= 0 }

datatype D = D(_k: int) {
  greatest lemma G[nat]() // error: in G#, _k would denote the implicit parameter, not this._k
    ensures Q(_k)
  {
  }
}

method Main() {
  var d := D(-1);
  d.G();
  assert d._k >= 0;
}
