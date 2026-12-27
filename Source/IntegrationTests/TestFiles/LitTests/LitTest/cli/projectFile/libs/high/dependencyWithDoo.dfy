// A .doo file among the files of a project passed with --library is read as a library, with the project verified
// (translate with a second project and --output, verify) or not (resolve). Verifying a project must not try to
// translate it, nor take in this file, given on the command line or on --stdin: its lemma would then count twice.
// RUN: %build -t:lib "%S/../low/wrappersLib.dfy" --output "%S/../dooProject/Output/wrappersLib.doo" > "%t"
// RUN: %translate cs %trargs --allow-warnings --library "%S/../dooProject/dfyconfig.toml" --library "%S/../safeMid/dfyconfig.toml" "%s" --output "%S/Output/dependencyWithDoo" >> "%t"
// RUN: %verify --library "%S/../dooProject/dfyconfig.toml" --stdin < "%s" >> "%t"
// RUN: %resolve --library "%S/../dooProject/dfyconfig.toml" "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"

module UsesDooLibrary {
  import Wrappers

  lemma SomeHasValue() ensures Wrappers.Some(1).value == 1 {}
}
