// RUN: %exits-with 1 %verify --boogie /compile:0 "%s" 2> "%t"
// RUN: %exits-with 1 %verify --boogie "-arith:5 /optimize" "%s" 2>> "%t"
// RUN: %exits-with 1 %verify --boogie /noSuchOption:1 "%s" 2>> "%t"
// /noVerify, which the legacy CLI also had, is Boogie's: with a value, it gets Boogie's errors, not the legacy CLI's.
// RUN: %exits-with 1 %verify --boogie /noVerify:1 "%s" 2>> "%t"
// /recursionBound, which Boogie documents but does not recognize, gets Boogie's error, not the legacy CLI's.
// RUN: %exits-with 1 %verify --boogie /recursionBound:3 "%s" 2>> "%t"
// A library's legacy option only fails the check that the library's --boogie matches.
// RUN: %exits-with 1 %verify --library "%S/Inputs/legacyBoogieLibrary/dfyconfig.toml" "%s" &>> "%t"
// RUN: %diff "%s.expect" "%t"

method M() {}
