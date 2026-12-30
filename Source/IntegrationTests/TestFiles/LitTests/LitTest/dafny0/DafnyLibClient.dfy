// Compiles a Dafny library to a .dll without the Dafny runtime, and uses the .dll from another Dafny program,
// which finds the library's Dafny source in the .dll.

// RUN: %build --spill-translation --include-runtime=false --target cs --output %S/Output/DafnyLib.dll %S/DafnyLib.dfy %S/DafnyLib-extern.cs > "%t"
// RUN: %run --spill-translation --input %binaryDir/DafnyRuntime.dll --input %S/Output/DafnyLib.dll "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"

module Client {
  import Library  // this lives in DafnyLib.dll
  import AmbiguousNestedModule = Library.AmbiguousNestedModule
  method Main() {
    Library.EntryPoint();
    AmbiguousNestedModule.EntryPoint();
    print "bye\n";
  }
}
