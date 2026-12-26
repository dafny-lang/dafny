// RUN: %testDafnyForEachResolver "%s" -- --resource-limit=0 --verification-time-limit=10

// The largest values that are accepted, and attributes whose arguments have no limit
method {:timeLimit 4294967} TimeLimit(x: int) requires x > 0 { assert x > -1; }
method {:timeLimitMultiplier 429496} TimeLimitMultiplier(x: int) requires x > 0 { assert x > -1; }
method {:rlimit 2147483} RLimit(x: int) requires x > 0 { assert x > -1; }
method {:resource_limit 2147483647} ResourceLimit(x: int) requires x > 0 { assert x > -1; }
method {:resource_limit "2147483647"} ResourceLimitString(x: int) requires x > 0 { assert x > -1; }
method {:vcs_max_splits 2147483647} {:vcs_max_cost 2147483647} {:vcs_max_keep_going_splits 2147483647} Splits(x: int) requires x > 0 { assert x > -1; }
method {:priority 99999999999} {:myAttribute 99999999999} Priority(x: int) requires x > 0 { assert x > -1; }

predicate P(x: int)
method Statements()
  requires forall x {:weight 2147483647} :: P(x)
{
  assert {:subsumption 2147483647} 99999999999 < 100000000000;
}
