
// RUN: %exits-with 4 %build --allow-axioms --relax-definite-assignment --boogie /verifySnapshots:3 --boogie /traceCaching:1 %S/Inputs/Snapshots8.dfy > "%t"
// RUN: %diff "%s.expect" "%t"
