"""Tests for `test-durations.py`."""

import importlib.util
import json
import tempfile
import unittest

from pathlib import Path

SPEC = importlib.util.spec_from_file_location("test_durations", Path(__file__).resolve().parent / "test-durations.py")
test_durations = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(test_durations)


def trx(results):
    """A .trx file with the given (test name, class name, outcome, duration) results."""
    definitions = "".join(
        f'<UnitTest name="{name}" id="id{i}"><TestMethod className="{class_name}" name="{name}"/></UnitTest>'
        for i, (name, class_name, _, _) in enumerate(results))
    rows = "".join(
        f'<UnitTestResult testId="id{i}" testName="{name}" outcome="{outcome}"'
        + (f' duration="{duration}"' if duration else "") + "/>"
        for i, (name, _, outcome, duration) in enumerate(results))
    return ('<TestRun xmlns="http://microsoft.com/schemas/VisualStudio/TeamTest/2010">'
            f"<TestDefinitions>{definitions}</TestDefinitions><Results>{rows}</Results></TestRun>")


class TestDurationsTest(unittest.TestCase):
    def test_medians_of_passing_runs(self):
        with tempfile.TemporaryDirectory() as directory:
            runs = Path(directory, "runs")
            (runs / "1").mkdir(parents=True)
            (runs / "2").mkdir()
            (runs / "1" / "shard.trx").write_text(trx([
                ("a.dfy", "IntegrationTests.LitTests", "Passed", "00:00:10.000"),
                ("b.dfy", "IntegrationTests.LitTests", "Failed", "00:00:05.000"),
                ("c.dfy", "IntegrationTests.LitTests", "NotExecuted", None),
                ("NS.Class.First", "NS.Class", "Passed", "00:00:01.000"),
                ("NS.Class.Second", "NS.Class", "Passed", "00:00:02.000"),
            ]))
            (runs / "2" / "shard.trx").write_text(trx([
                ("a.dfy", "IntegrationTests.LitTests", "Passed", "00:00:20.000"),
                ("b.dfy", "IntegrationTests.LitTests", "Passed", "00:01:07.000"),
                ("NS.Class.First", "NS.Class", "Passed", "00:00:03.000"),
                ("NS.Class.Second", "NS.Class", "Failed", "00:00:04.000"),
            ]))
            output = Path(directory, "test-durations.json")
            test_durations.main([str(output), str(runs)])
            self.assertEqual(json.loads(output.read_text()),
                             # A lit test is a collection of its own; a class's tests are summed under its name.
                             {"a.dfy": 15.0, "b.dfy": 67.0, "c.dfy": 0.0, "NS.Class": 3.0})


if __name__ == "__main__":
    unittest.main()
