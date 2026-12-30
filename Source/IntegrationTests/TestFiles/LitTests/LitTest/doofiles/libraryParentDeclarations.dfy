// RUN: %build -t:lib "%S/Inputs/parentDeclarationsLibrary.dfy" --output "%S/Output/parentDeclarationsLibrary.doo" > "%t"
// RUN: %resolve "%s" --library "%S/Output/parentDeclarationsLibrary.doo" >> "%t"
// RUN: %diff "%s.expect" "%t"

// The program imports P.D only, but resolution keeps P.C, which a declaration of P names without importing it.

module Client {
  import P.D

  const d := D.y
}
