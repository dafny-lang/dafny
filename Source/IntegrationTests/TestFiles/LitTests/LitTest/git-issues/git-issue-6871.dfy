// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %audit "%S/Inputs/git-issue-6871-assumptions.dfy" >> "%t"
// RUN: %exits-with 3 %build --allow-warnings "%S/Inputs/git-issue-6871-assumptions.dfy" >> "%t"
// RUN: %audit --report-format md-ietf "%S/Inputs/git-issue-6871-include.dfy" >> "%t"
// RUN: %exits-with 3 %run --test-assumptions Externs --allow-external-contracts "%S/Inputs/git-issue-6871-extern.dfy" --input "%S/Inputs/git-issue-6871-extern-impl.cs" >> "%t"
// RUN: %diff "%s.expect" "%t"

datatype D = A | B(n: int)

iterator Match(d: D) {
  match d {
    case A =>
    case B(n) => assert n == 0; // error
  }
  var x := match d case A => 1 case B(n) => n;
  assert false; // error
}
