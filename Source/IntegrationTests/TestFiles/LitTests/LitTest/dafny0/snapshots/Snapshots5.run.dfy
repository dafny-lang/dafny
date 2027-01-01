// RUN: %exits-with 3 %build --allow-axioms --relax-definite-assignment --allow-deprecation --boogie /verifySnapshots:2 --boogie /traceCaching:1 %S/Inputs/Snapshots5.dfy > "%t"
// RUN: %diff "%s.expect" "%t"
