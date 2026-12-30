// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"

datatype Body = Body(n: int, h: int -> int := (x: int) => F(n)) // error: mutual recursion not allowed in default values
function F(n: int): int {
  Body(n).h(0)
}

datatype Stmt = Stmt(n: int, k: int := assert I(n) == I(n); 0) // error: mutual recursion not allowed in default values
function I(n: int): int {
  Stmt(n).k
}
