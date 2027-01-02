// RUN: %exits-with 2 %verify --type-system-refresh --general-traits=datatype --general-newtypes "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// Functions must not be stored in the heap where they can reach themselves (see also git-issue-6939.dfy)

trait Value { }
datatype Wrapper extends Value = Wrapper(f: object -> int)
newtype Functions = m: map<int, () ~> bool> | true

class InTrait {
  const v: Value
  constructor (v: Value) { this.v := v; } // error
}
class InNewtype {
  var functions: Functions
  constructor (functions: Functions) { this.functions := functions; } // error
}
