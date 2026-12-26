// Used by git-issue-6871.dfy: an included iterator's body is not audited, like an included method's
include "git-issue-6871-assumptions.dfy"

iterator OwnAssume() yields (ghost x: int) {
  assume {:axiom} x == 2;
}
