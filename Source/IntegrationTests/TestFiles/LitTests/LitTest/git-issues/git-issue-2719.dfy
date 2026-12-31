// RUN: %exits-with 1 %build foobar.dll "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
