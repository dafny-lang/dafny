// RUN: %exits-with 1 %baredafny verify "%S/dfyconfig.toml" 2> "%t"
// RUN: %diff "%s.expect" "%t"

method M() {}
