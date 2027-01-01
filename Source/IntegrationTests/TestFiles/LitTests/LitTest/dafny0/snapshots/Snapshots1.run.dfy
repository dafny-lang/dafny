// RUN: %exits-with 4 %build --allow-axioms --relax-definite-assignment --allow-deprecation --boogie /verifySnapshots:2 --boogie /traceCaching:1 %S/Inputs/Snapshots1.dfy > "%t"
// RUN: %diff "%s.expect" "%t"
