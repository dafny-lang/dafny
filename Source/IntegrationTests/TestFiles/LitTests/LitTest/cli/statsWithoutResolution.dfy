// /stats and /funcCallGraph describe the resolved program, which /noResolve and /noTypecheck skip.

// RUN: %exits-with 0 %dafny /noResolve /stats /funcCallGraph "%s"
// RUN: %exits-with 0 %dafny /noTypecheck /stats /funcCallGraph "%s"

method M() {
}
