// RUN: %testDafnyForEachResolver --expect-exit-code=2 "%s" -- --resource-limit=0 --verification-time-limit=10

// Integer literals in attributes that do not fit in the machine integers of the verifier crashed it, or gave another
// limit. Each attribute here is an error.

method {:timeLimit 4294968} TimeLimit() { }

@TimeLimit(99999999999)
method AtTimeLimit() { }

method {:timeLimitMultiplier 429497} TimeLimitMultiplier() { } // times the time limit of 10 seconds

method {:rlimit 2147484} RLimit() { }

method {:rlimit 5000000} RLimitWrapsAround() { } // gave a limit of 705032704 instead of 5000000000

method {:resource_limit 2147483648} ResourceLimit() { }

method {:resource_limit "3e9"} ResourceLimitString() { }

method {:vcs_max_splits 2147483648} {:vcs_max_cost 2147483648} {:vcs_max_keep_going_splits 2147483648} Splits() { }

method {:testInline 2147483648} TestInline() { }

iterator {:timeLimit (0xFFFF_FFFF_FFFF)} Iterator() { }

newtype {:timeLimit 99999999999} Newtype = x: int | 0 <= x

function {:fuel 2147483647} Fuel(n: nat): nat { if n == 0 then 0 else Fuel(n - 1) }

function {:fuel 99999999999, 100000000000} FuelLowHigh(n: nat): nat { if n == 0 then 0 else FuelLowHigh(n - 1) }

@Fuel(99999999999)
function AtFuel(n: nat): nat { if n == 0 then 0 else AtFuel(n - 1) }

function F(n: nat): nat { if n == 0 then 0 else F(n - 1) }

predicate P(x: int)

method Statements()
  requires forall x {:weight 2147483648} :: P(x)
{
  assert {:fuel F, 99999999999} F(0) == 0;
  assert {:subsumption 2147483648} P(3);
}
