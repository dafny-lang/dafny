// RUN: %verify --solver-log="log.smt2" --resource-limit 10e3 "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %OutputCheck --file-to-check "log.smt2" "%s"
// Boogie's own option, which --solver-log does not reset.
// RUN: rm -f boogieLog.smt2
// RUN: %verify --boogie /proverLog:boogieLog.smt2 --resource-limit 10e3 "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %OutputCheck --file-to-check "boogieLog.smt2" "%s"
// CHECK: rlimit 10000\)
method m() {
  assert 1 + 1 == 2;
}
