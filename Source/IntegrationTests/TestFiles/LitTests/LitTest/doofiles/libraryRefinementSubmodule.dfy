// RUN: %build -t:lib "%S/Inputs/refinementSubmoduleLibrary.dfy" --output "%S/Output/refinementSubmoduleLibrary.doo" > "%t"
// RUN: %resolve "%s" --library "%S/Output/refinementSubmoduleLibrary.doo" >> "%t"
// RUN: %diff "%s.expect" "%t"

// The program uses Impl.Other only, but Impl also keeps its submodule P,
// which fills the abstract import P of the module Base that Impl refines.

module Client {
  import Impl.Other

  method Main() {
    print Other.z, "\n";
  }
}
