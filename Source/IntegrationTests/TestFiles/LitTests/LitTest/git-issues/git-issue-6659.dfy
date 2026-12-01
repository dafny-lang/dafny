// RUN: %exits-with 2 %baredafny resolve --use-basename-for-filename --show-snippets:false --type-system-refresh=false --general-newtypes=false "%s" > "%t"
// RUN: %exits-with 2 %baredafny resolve --use-basename-for-filename --show-snippets:false --type-system-refresh=true --general-newtypes=true "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"

// A value that holds an imap or iset may have infinitely many values below it. Each module is resolved
// on its own, so the error in one does not stop the checks in the other.

module Predicates {
  datatype Tree = Node(m: imap<int, Tree>) | Leaf

  greatest predicate Below[nat](s: Tree) {
    exists t :: t < s && Below(t)
  }

  // The values below a Bag include those of its iset, whatever their own type holds
  datatype Bag = Bag(items: iset<List>)

  greatest predicate BelowABag[nat](s: List, b: Bag) {
    exists t: List :: t < b && BelowABag(t, b)
  }

  greatest predicate AboveABag[nat](s: List, b: Bag) {
    exists t: List :: b > t && AboveABag(t, b)
  }

  // A type parameter may stand for a type that holds an imap
  datatype GenericList<X> = GNil | GCons(X, GenericList<X>)

  greatest predicate BelowAGenericList<X>[nat](s: GenericList<X>) {
    exists t: GenericList<X> :: t < s && BelowAGenericList(t)
  }

  // Legal: a value without an imap or iset has finitely many values below it
  datatype List = Nil | Cons(int, List)

  greatest predicate BelowAList[nat](s: List) {
    exists t :: t < s && BelowAList(t)
  }
}

module SetComprehension {
  datatype Tree = Node(m: imap<int, Tree>) | Leaf

  ghost function Below(s: Tree): set<Tree> {
    set t | t < s
  }
}
