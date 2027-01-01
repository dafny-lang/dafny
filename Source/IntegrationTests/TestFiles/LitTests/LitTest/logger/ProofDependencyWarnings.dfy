// RUN: %baredafny verify --use-basename-for-filename --allow-axioms --show-snippets false --verify-included-files --warn-contradictory-assumptions --warn-redundant-assumptions --allow-warnings "%s" > "%t.new"
// RUN: %diff "%s.expect" "%t.new"
// dafny build reports the warnings through its own code
// RUN: %exits-with 3 %baredafny build --use-basename-for-filename --allow-axioms --show-snippets false --verify-included-files --warn-contradictory-assumptions --warn-redundant-assumptions --allow-warnings "%s" > "%t.old"
// RUN: %diff "%s.expect2" "%t.old"

include "ProofDependencies.dfy"
