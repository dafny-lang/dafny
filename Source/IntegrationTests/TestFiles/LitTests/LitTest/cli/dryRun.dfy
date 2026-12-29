// RUN: %verify --dry-run --solver-path does/not/exist --progress Symbol --bprint "%t.bpl" "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %exits-with 4 %verify --bprint "%t.verify.bpl" "%s" > "%t.verify"
// RUN: %diff "%t.verify.bpl" "%t.bpl"

// Verification would fail for two reasons: the solver path does not exist, and the postcondition does not hold.
// Nothing gets verified, so there is no progress to report. The Boogie program is the one that verification checks.
method NeverHolds() ensures false {
}
