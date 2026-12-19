// RUN: %exits-with 1 %baredafny resolve --use-basename-for-filename "%s" "%S/BadDoo.doo" > "%t"
// RUN: %exits-with 1 %baredafny resolve --use-basename-for-filename "%s" "%S/ManifestWithoutOptions.doo" >> "%t"
// RUN: %diff "%s.expect" "%t"

// The input .doo files are malformed: one is not a zip file, the other's manifest has no options

const c := 42
