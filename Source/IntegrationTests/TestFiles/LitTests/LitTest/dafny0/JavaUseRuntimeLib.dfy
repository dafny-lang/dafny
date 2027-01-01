// RUN: %build --include-runtime=false --target java --output %S/Output/DafnyConsole.jar "%s" > "%t"
// RUN: java -cp %binaryDir/DafnyRuntime.jar%{pathsep}%S/Output/DafnyConsole.jar DafnyConsole >> "%t"
// RUN: %diff "%s.expect" "%t"

module DafnyConsoleMod { // TODO if we name this DafnyConsole, then Java compilation fails
  method Main() {
    print "bye\n";
  }
}
