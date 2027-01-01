---
title: Does Dafny verify methods in parallel?
---

## Question

Does Dafny verify methods in parallel?

## Answer

When used on the command-line, Dafny verifies several methods at once, by default on half of the available
cores, a number that the option `--cores` sets. It attempts to prove all the assertions in a method in one go,
but attributes related to _verification condition splitting_, such as `{:split_here}` and `{:vcs_max_splits}`,
can break up the work within a method.

When used in the IDE, the default is concurrent execution of proof attempts.

