// RUN: %testDafnyForEachResolver "%s"

datatype Color = Red | Blue

class C {
  constructor Init(x: int) { }
}

method Test(color: Color) {
  match color
  case Red =>
    var v := new C.Init(165);
  case Blue =>
}
