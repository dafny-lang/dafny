// RUN: %baredafny resolve "" "%s" > "%t"
// RUN: %baredafny resolve '' "%s" >> "%t"
// RUN: %baredafny verify --boogie '' "%s" >> "%t"
// RUN: %baredafny verify --boogie ' /vcsLoad:2  /vcsCores:1 ' "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"

method Foo() {}
