// RUN: %build -t:lib --allow-warnings "%S/Inputs/unusedModuleWarningLibrary.dfy" --output "%S/Output/unusedModuleWarningLibrary.doo" > "%t"
// RUN: %resolve --allow-warnings "%s" --library "%S/Output/unusedModuleWarningLibrary.doo" >> "%t"
// RUN: %diff "%s.expect" "%t"

// Both library modules have the same warning. Resolution reports it for Used only, since it leaves out Unused,
// which the program does not use.

module Client {
  import Used
}
