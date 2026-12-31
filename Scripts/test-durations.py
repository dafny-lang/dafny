#!/usr/bin/env python3
"""Write the test-durations.json that balances the CI shards of a test project.

usage: test-durations.py OUTPUT TRX_OR_DIRECTORY...

TestCollectionShardFilter (Source/XUnitExtensions) deals the test collections out to the shards by these
durations. A row of a file theory (a lit test) is a collection of its own and is keyed by its display name;
the tests of a class share its collection, so they are summed under the class name. Each key gets the median,
over the given .trx files, of the runs where none of its tests failed (a skipped test counts as taking no time):
a .trx from a sharded run holds a collection only once, so give several runs' files to smooth out runner noise.
Directories are searched for .trx files. A .trx does not name collections, so the tests of a class in a named
[Collection] are keyed by the class too, which the shard filter does not look up: such a collection counts as an
average one.

To refresh Source/IntegrationTests/test-durations.json from the last 16 green pull request runs of "Build and Test":
  gh run list --repo dafny-lang/dafny --workflow msbuild.yml --event pull_request --status success --limit 16 \
    --json databaseId --jq '.[].databaseId' |
    xargs -I{} gh run download {} --repo dafny-lang/dafny --pattern 'integration-test-diagnostics-ubuntu-*' --dir runs/{}
  python3 Scripts/test-durations.py Source/IntegrationTests/test-durations.json runs
"""

import json
import os
import statistics
import sys
import xml.etree.ElementTree as ElementTree

TRX_NAMESPACE = "{http://microsoft.com/schemas/VisualStudio/TeamTest/2010}"


def parse_duration(text):
    hours, minutes, seconds = text.split(":")
    return int(hours) * 3600 + int(minutes) * 60 + float(seconds)


def trx_files(paths):
    for path in paths:
        if os.path.isdir(path):
            for directory, _, names in sorted(os.walk(path)):
                for name in sorted(names):
                    if name.endswith(".trx"):
                        yield os.path.join(directory, name)
        else:
            yield path


def collection_durations(trx_path):
    """The passing collections of one .trx file and how long each took."""
    root = ElementTree.parse(trx_path).getroot()
    class_names = {}
    for test in root.iter(TRX_NAMESPACE + "UnitTest"):
        method = test.find(TRX_NAMESPACE + "TestMethod")
        if method is not None:
            class_names[test.get("id")] = method.get("className")
    durations = {}
    failed = set()
    for result in root.iter(TRX_NAMESPACE + "UnitTestResult"):
        name = result.get("testName")
        class_name = class_names.get(result.get("testId"))
        # A method's display name starts with its class's; a theory row's is its own.
        key = class_name if class_name and name.startswith(class_name + ".") else name
        outcome = result.get("outcome")
        if outcome not in ("Passed", "NotExecuted"):
            failed.add(key)
            continue
        # A skipped test (NotExecuted) costs next to nothing.
        duration = result.get("duration")
        durations[key] = durations.get(key, 0.0) + (parse_duration(duration) if duration else 0.0)
    return {key: duration for key, duration in durations.items() if key not in failed}


def main(arguments):
    if len(arguments) < 2:
        sys.exit(__doc__)
    output, inputs = arguments[0], arguments[1:]
    samples = {}
    files = list(trx_files(inputs))
    if not files:
        sys.exit("No .trx files found in " + " ".join(inputs))
    for path in files:
        for key, duration in collection_durations(path).items():
            samples.setdefault(key, []).append(duration)
    durations = {key: round(statistics.median(values), 1) for key, values in sorted(samples.items())}
    with open(output, "w", encoding="utf-8", newline="\n") as file:
        json.dump(durations, file, indent=0, sort_keys=True)
        file.write("\n")
    print(f"{output}: {len(durations)} collections, {sum(durations.values()) / 60:.0f} minutes, from {len(files)} files")


if __name__ == "__main__":
    main(sys.argv[1:])
