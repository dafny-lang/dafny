// RUN: %testDafnyForEachResolver "%s"

// Module-level consts without a type are resolved before the module's datatypes.

datatype Mode = Owned | Loaned
const discriminator := (m: Mode) => m.Owned?

datatype Cell = Cell(value: int)
const destructor := (c: Cell) => c.value

datatype Foo = Foo(x: int)
const constructorCall := Foo.Foo(0)

datatype D = Mk(x: int)
const casePattern := (d: D) => var Mk(x) := d; x

// Ctor names two constructors, because a match first resolves a unique constructor name as an expression,
// which resolves its datatype.
datatype P = Ctor(x: int)
datatype Q = Ctor(y: int)
const matchPattern := (p: P) => match p { case Ctor(x) => x }
