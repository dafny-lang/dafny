module Used {
  method M(x: int) returns (y: int)
    ensures y == old(x)
  {
    y := x;
  }
}

module Unused {
  method M(x: int) returns (y: int)
    ensures y == old(x)
  {
    y := x;
  }
}
