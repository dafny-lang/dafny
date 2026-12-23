// RUN: %tobinary %s > %t.dbin
// RUN: ! %resolve --check-source-location-consistency --input-format Binary --stdin < %t.dbin > %t
// RUN: ! %resolve %s >> %t
// RUN: %OutputCheck --file-to-check "%t" "%s"
// CHECK-L: inputFormatAbstractImport.dfy(14,9): Error: a compiled module (Client) is not allowed to import an abstract module (Counter)
// CHECK-L: inputFormatAbstractImport.dfy(14,9): Error: a compiled module (Client) is not allowed to import an abstract module (Counter)

abstract module Counter {
  export provides Next
  function Next(n: int): int
}

module Client {
  import Counter // error: Counter's export set belongs to an abstract module
}
