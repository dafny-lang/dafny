// RUN: %testDafnyForEachResolver --expect-exit-code=2 "%s"

// These constants crashed the resolver.

method Diverge() returns (r: int) decreases * { r := 1; }
const InfiniteLoop: int := assert true by { while true decreases * { } } 3
const DivergingCall: int := assert true by { var y := Diverge(); } 3
