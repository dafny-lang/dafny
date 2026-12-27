// RUN: %testDafnyForEachResolver --expect-exit-code=2 "%s" -- --general-traits=datatype

// A value that holds an imap or iset may have infinitely many values below it. Each module is resolved
// on its own, so the error in one does not stop the checks in the other.

module Hidden {
  export provides Tree

  datatype Tree = Node(m: imap<int, Tree>) | Leaf
}

module Predicates {
  import Hidden

  // The values below a Forest include those below its trees
  datatype Tree = Node(m: imap<int, Tree>) | Leaf
  datatype Forest = Forest(trees: seq<Tree>)

  greatest predicate BelowAForest[nat](s: Tree, f: Forest) {
    exists t: Tree :: t < f && BelowAForest(t, f)
  }

  // The values below a Bag include those of its iset, whatever their own type holds
  datatype Bag = Bag(items: iset<List<int>>)

  greatest predicate BelowABag[nat](s: List<int>, b: Bag) {
    exists t: List<int> :: t < b && BelowABag(t, b)
  }

  greatest predicate AboveABag[nat](s: List<int>, b: Bag) {
    exists t: List<int> :: b > t && AboveABag(t, b)
  }

  // A type parameter, a non-reference trait or a hidden type may stand for a type that holds an imap
  datatype List<X> = Nil | Cons(X, List<X>)

  greatest predicate BelowAGenericList<X>[nat](s: List<X>) {
    exists t: List<X> :: t < s && BelowAGenericList(t)
  }

  trait Tr {}

  greatest predicate BelowATraitList[nat](s: List<Tr>) {
    exists t: List<Tr> :: t < s && BelowATraitList(t)
  }

  greatest predicate BelowAHiddenList[nat](s: List<Hidden.Tree>) {
    exists t: List<Hidden.Tree> :: t < s && BelowAHiddenList(t)
  }

  // Legal: a value without an imap or iset has finitely many values below it, so a bound below one suffices
  greatest predicate BelowAList[nat](s: List<int>, b: Bag) {
    exists t: List<int> :: t < b && t < s && BelowAList(t, b)
  }
}

module SetComprehension {
  datatype Tree = Node(m: imap<int, Tree>) | Leaf

  ghost function Below(s: Tree): set<Tree> {
    set t | t < s
  }
}
