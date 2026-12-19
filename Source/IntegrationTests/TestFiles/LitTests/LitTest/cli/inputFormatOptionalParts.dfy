// RUN: %tobinary %s > %t.dbin
// RUN: %resolve --allow-warnings --input-format Binary --stdin < %t.dbin > %t
// RUN: %diff "%s.expect" "%t"

method WhileStar() {
  while *
}

lemma Lemma()

greatest predicate GreatestPredicate()

greatest lemma GreatestLemma()

iterator Iterator()
