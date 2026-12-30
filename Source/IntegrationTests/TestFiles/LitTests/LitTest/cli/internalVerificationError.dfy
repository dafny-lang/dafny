// `verify`, also with `--dry-run`, and `measure-complexity` report an error during verification and exit with the code
// of a verification error. A prelude that also declares the type constructor of C? makes the Boogie program fail to
// resolve, and a solver log in a missing directory makes the verification of each of M's two isolated assertions fail.
// RUN: %sed 's/^type Ty;/type Ty; function Tclass._module.C?(): Ty;/' "%binaryDir/DafnyPrelude.bpl" > "%t.bpl"
// RUN: %exits-with 4 %verify --prelude "%t.bpl" "%s" > "%t"
// RUN: %exits-with 4 %verify --dry-run --prelude "%t.bpl" "%s" >> "%t"
// RUN: %exits-with 4 %baredafny measure-complexity --prelude "%t.bpl" "%s" >> "%t"
// RUN: %exits-with 4 %verify --isolate-assertions --solver-log "%t.missing/log.smt2" "%s" >> "%t"
// RUN: %OutputCheck --file-to-check "%t" "%s"
// CHECK: internalVerificationError\.dfy\(16,9\): Error: Internal error occurred during verification:
// CHECK: internalVerificationError\.dfy\(16,9\): Error: Internal error occurred during verification:
// CHECK: internalVerificationError\.dfy\(16,9\): Error: Internal error occurred during verification:
// CHECK: internalVerificationError\.dfy\(16,9\): Error: System\.IO\.DirectoryNotFoundException:

class C {
  method M() {
    assert 1 + 1 == 2;
    assert 2 + 2 == 4;
  }
}
