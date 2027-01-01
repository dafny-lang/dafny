// RUN: %exits-with 2 %verify "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// Compiled code does not have the values of ghost constructor arguments, so a compiled match
// cannot test them against a literal, a constant or a constructor.

datatype D = D(ghost x: int, y: int)
datatype Option = None | Some(v: int)
datatype E = E(ghost o: Option, y: int)
datatype Pair = Pair(a: int, b: int)
datatype F = F(ghost p: Pair, y: int)

const Zero := 0

method Statement(d: D) returns (r: int) {
  match d {
    case D(0, y) => r := 1; // error: the match is ghost
    case D(_, y) => r := 2; // error: the match is ghost
  }
}

method Expression(d: D) returns (r: int) {
  var a := match d case D(0, y) => 1 case D(_, y) => 2;
  r := a; // error: a is ghost
}

function Literal(d: D): int {
  match d
  case D(0, y) => 1 // error: match expression is not compilable
  case D(_, y) => 2
}

function Constant(d: D): int {
  match d
  case D(Zero, y) => 1 // error: match expression is not compilable
  case D(_, y) => 2
}

function Constructor(e: E): int {
  match e
  case E(None, y) => 1 // error: match expression is not compilable
  case E(_, y) => 2
}

function Nested(f: F): int {
  match f
  case F(Pair(0, _), y) => 1 // error: match expression is not compilable
  case F(_, y) => 2
}

// The following are allowed

ghost function GhostFunction(d: D): int {
  match d
  case D(0, y) => 1
  case D(_, y) => 2
}

method GhostOut(d: D) returns (ghost r: int) {
  match d {
    case D(0, y) => r := 1;
    case D(_, y) => r := 2;
  }
}

// Pair has only one constructor, so Pair(a, b) does not test anything
function Bindings(f: F): int {
  match f
  case F(Pair(a, b), 0) => 0
  case F(p, y) => y
}
