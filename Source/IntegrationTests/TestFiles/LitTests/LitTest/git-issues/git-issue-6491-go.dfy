// RUN: %run --target go "%s" --input %S/Inputs/BoxPkg.go --input %S/Inputs/Lids.go > "%t"
// RUN: %diff "%s.expect" "%t"

// Objects of classes implemented in Go stay apart in a set even when their fields are equal: box,
// whose Go type is capitalized, occurs only as an element type, Go creates the Cells, which Dafny
// code holds only as `object`, and String, whose module is not compiled, keeps a name that Go names
// of Dafny's own classes avoid and has a member with a body. Equal values of an extern type still merge.
module {:extern "BoxPkg"} BoxPkg {
  class box { }
  method {:extern} {:axiom} TwoBoxes() returns (s: set<box>)
    ensures |s| == 2

  class Cell { }
  method {:extern} {:axiom} MakeCell() returns (o: object)
    ensures fresh(o)

  type {:extern} Value(==)
  function {:extern} MakeValue(b: bool): Value
}

module {:compile false} Lids {
  class {:extern} String {
    predicate Valid() { true }
    constructor {:extern} ()
  }
}

module Repro {
  import opened BoxPkg
  import Lids

  method Run() {
    var boxes := TwoBoxes();
    assert |boxes| == 2;
    print |boxes|, "\n";

    var c := new Lids.String();
    var d := new Lids.String();
    assert |{c, d}| == 2;
    print |{c, d}|, "\n";

    var v := MakeValue(true);
    var w := MakeValue(true);
    assert |{v, w}| == 1;
    print |{v, w}|, "\n";
  }
}

method Main() {
  var a := BoxPkg.MakeCell();
  var b := BoxPkg.MakeCell();
  assert |{a, b}| == 2;
  print |{a, b}|, "\n";
  Repro.Run();
}
