// RUN: %exits-with 1 %verify --boogie "noDashAtStart" %s 2> %t
// RUN: %exits-with 1 %verify --boogie "/noSuchBoogieOption" %s 2>> %t
// RUN: %diff "%s.expect" "%t"

method Foo() { }