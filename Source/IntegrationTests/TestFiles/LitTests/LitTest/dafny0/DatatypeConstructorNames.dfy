// RUN: %testDafnyForEachResolver --expect-exit-code=2 "%s"

datatype Dt = A | B(x: int) | B(y: int)  // error: duplicate constructor name
datatype Et = C?(z: int) | D(z: int)  // error: constructor name ends with '?'

// d.(y := 3) can only build the invalid B, so it checks no discriminator; e.(z := 0) first checks that of the invalid C?
function UpdateD(d: Dt): Dt {
  d.(y := 3)
}

function UpdateE(e: Et): Et {
  e.(z := 0)
}
