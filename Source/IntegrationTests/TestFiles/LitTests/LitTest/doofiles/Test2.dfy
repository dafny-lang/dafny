// RUN: %exits-with 1 %baredafny resolve --use-basename-for-filename "%s" "%S/BadDoo.doo" > "%t"
// RUN: %exits-with 1 %baredafny resolve --use-basename-for-filename "%s" "%S/ManifestWithoutOptions.doo" >> "%t"
// RUN: %diff "%s.expect" "%t"

// BadDoo.doo is not a zip file, and the manifest of ManifestWithoutOptions.doo has no [options] table

const c := 42
