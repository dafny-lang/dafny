#!/usr/bin/env python3
"""Write the test-durations.json that balances the CI shards of a test project.

usage: test-durations.py OUTPUT TRX_OR_DIRECTORY...

TestCollectionShardFilter (Source/XUnitExtensions) deals the test collections out to the shards by these
durations: each collection gets the median, over the given .trx files, of how long its tests took in the files
where none of them failed. A sharded run holds each collection once, and runners differ in speed, so give it
several runs.

To refresh Source/IntegrationTests/test-durations.json from the last 16 green pull request runs of "Build and Test":
  runs=$(mktemp -d)
  gh run list --repo dafny-lang/dafny --workflow msbuild.yml --event pull_request --status success --limit 16 \
    --json databaseId --jq '.[].databaseId' |
    xargs -I{} gh run download {} --repo dafny-lang/dafny --pattern 'integration-test-diagnostics-ubuntu-*' --dir "$runs/{}"
  python3 Scripts/test-durations.py Source/IntegrationTests/test-durations.json "$runs"
"""

import glob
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
        yield from glob.glob(os.path.join(path, "**", "*.trx"), recursive=True) if os.path.isdir(path) else [path]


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
        # A class's tests are named <class>.<method>; a lit test is named after its file.
        key = class_name if class_name and name.startswith(class_name + ".") else name
        outcome = result.get("outcome")
        if outcome not in ("Passed", "NotExecuted"):
            failed.add(key)
            continue
        durations[key] = durations.get(key, 0.0) + parse_duration(result.get("duration"))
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
    durations = {key: round(statistics.median(values)) for key, values in samples.items()}
    with open(output, "w", encoding="utf-8", newline="\n") as file:
        json.dump(durations, file, indent=0, sort_keys=True)
        file.write("\n")
    print(f"{output}: {len(durations)} collections, {sum(durations.values()) / 60:.0f} minutes, from {len(files)} files")


if __name__ == "__main__":
    main(sys.argv[1:])
