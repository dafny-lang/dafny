// RUN: %build -t:lib "%S/Inputs/importThroughAliasLibrary.dfy" --output "%S/Output/importThroughAliasLibrary.doo" > "%t"
// RUN: %resolve "%s" --library "%S/Output/importThroughAliasLibrary.doo" >> "%t"
// RUN: %diff "%s.expect" "%t"

// The alias X denotes Other, which has neither Y nor W, so the imports of X.Y and X.W`E skip it
// and reach the library's modules X.Y and X.W.

module Other {
  const e := 2
}

module Outer {
  import X = Other

  module Inner {
    import Z = X.Y

    method Print() {
      print Z.c, "\n";
    }
  }
}

module Sibling {
  import X = Other
  import Z = X.W`E

  method Print() {
    print Z.c, X.e, "\n";
  }
}
