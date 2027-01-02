// RUN: %testDafnyForEachResolver --expect-exit-code=2 "%s" -- --resource-limit=2000000000

// With --resource-limit, {:timeLimitMultiplier} multiplies the resource limit
method {:timeLimitMultiplier 1} One() { }
method {:timeLimitMultiplier 2} Two() { } // error
