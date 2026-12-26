// RUN: %testDafnyForEachResolver --expect-exit-code=2 "%s"

const Large := 1e99999999999 // error
const Small := 1.5e-99999999999 // error
const Fine := 1.5e-3
