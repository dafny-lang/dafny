// A dead solver fails verification without crashing /xml or the text logger.
// RUN: %exits-with 4 %build --solver-path /usr/bin/false --boogie /xml:"%t.xml" --log-format text "%s" > "%t"
// RUN: %OutputCheck --file-to-check "%t" "%s"
// CHECK: Dafny program verifier finished with 0 verified, 0 errors, 1 solver exceptions
// CHECK: Overall outcome: SolverException
// UNSUPPORTED: windows

method M() {
  assert 1 + 1 == 2;
}
