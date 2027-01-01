---
title: "Prover error: Unexpected prover response (getting info about 'unknown' response): (:reason-unknown 'Overflow encountered when expanding old_vector')"
---

This error is caused by a bug in the Z3 backend tool used by Dafny. 
The best you can do is to try to change the verification condition sent to Z3 by splitting it up, using various Dafny options and attributes like `{:split_here}`, `{:focus}`, `{:vcs_max_splits}`, `--isolate-assertions`, and `--boogie /randomSeed:<n>`.

