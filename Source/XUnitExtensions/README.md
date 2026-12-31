# XUnitExtensions

This package contains extensions for the [xUnit](https://xunit.net/) testing framework in two categories:

1. A [special case](FileTheoryAttribute.cs) of parameterized `Theory` tests where each test case is encoded as a file, 
   and allowing such test cases to be executed in parallel (xUnit does not support parallel
   execution within a single `Theory` out of the box) and/or in separate shards across multiple machines.
   The `XUNIT_SHARD` and `XUNIT_SHARD_COUNT` environment variables select a shard. If a `test-durations.json` lies
   next to the test assembly, [`TestCollectionShardFilter`](TestCollectionShardFilter.cs) gives each shard about
   the same amount of work by those durations and runs its longest tests first; without the file it deals the test
   collections out in turn. [`Scripts/test-durations.py`](../../Scripts/test-durations.py) writes the file from the
   `.trx` files of a CI run.
2. An [alternate interpreter](Lit/LitTestCase.cs) for [LLVM Integrated Tester (LIT)](https://llvm.org/docs/CommandGuide/lit.html) tests, allowing
   a test suite using the LIT syntax to be run as a `Theory`.