// dafny should emit exit value 1
// RUN: ! %baredafny /xyz /useBasenameForFilename  > "%t"
// RUN: %diff "%s.expect" "%t"
// UNSUPPORTED: windows
