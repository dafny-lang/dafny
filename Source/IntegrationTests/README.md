# IntegrationTests

This .NET test project executes all of the LIT integration tests under the [`LitTest`](TestFiles/LitTests/LitTest) directory
using the [xUnit-based LIT interpreter](../XUnitExtensions/).

In CI the tests run in shards, which [`test-durations.json`](test-durations.json) balances: it says how long each
test took in recent pull request runs. A test it does not list counts as an average one, so new tests need no
update. When the shards drift apart, refresh it from the `integration-test-diagnostics-ubuntu-24.04-*` artifacts
of a few pull request runs, as [`Scripts/test-durations.py`](../../Scripts/test-durations.py) describes.
