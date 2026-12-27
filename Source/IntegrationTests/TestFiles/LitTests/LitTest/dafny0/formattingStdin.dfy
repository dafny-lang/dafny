// RUN: %exits-with 1 %baredafny format --stdin 2> "%t"
// RUN: %exits-with 5 %stdin "function f(): int\n{\n0\n}\n" %baredafny format --check --stdin >> "%t"
// RUN: %diff "%s.expect" "%t"
