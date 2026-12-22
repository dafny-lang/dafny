"""Tests for `prepare_release.py`, and for the release notes of this repository."""

# pylint: disable=protected-access

import contextlib
import doctest
import io
import json
import os
import subprocess
import sys
import tempfile
import unittest
import urllib.error

from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))
import prepare_release  # pylint: disable=wrong-import-position
from prepare_release import NewsFragments, Release  # pylint: disable=wrong-import-position

BUILD_PROPS = """<Project>
  <PropertyGroup>
    <VersionPrefix>4.11.0</VersionPrefix>
  </PropertyGroup>
</Project>
"""

def git(*args: str, cwd: Path) -> str:
    return subprocess.run(["git", *args], cwd=cwd, capture_output=True, check=True,
                          encoding="utf-8").stdout.strip()

class ThisRepositoryTest(unittest.TestCase):
    ROOT = Path(__file__).resolve().parent.parent
    NEWS = Path(Release.NEWSFRAGMENTS_PATH)

    def test_every_release_note_is_where_prepare_reads_it(self) -> None:
        self.assertEqual(NewsFragments.misplaced(self.ROOT, self.NEWS), [], f"Move these to {self.NEWS}/.")
        self.assertEqual([p.name for p in NewsFragments.from_directory(str(self.ROOT / self.NEWS)).unrecognized], [],
                         "Rename these to <issue>.<kind>, <PR>.<kind> or <description>.<kind>.")

    def test_a_release_keeps_the_news_directory(self) -> None:
        self.assertTrue((self.ROOT / self.NEWS / "README.md").is_file(),
                        "A release deletes every note, and Git does not keep an empty directory.")

    def test_release_names_an_existing_deep_tests_workflow(self) -> None:
        self.assertTrue((self.ROOT / ".github/workflows" / Release.DEEPTESTS_WORKFLOW).is_file())

class ReleaseTest(unittest.TestCase):
    """Runs `Release` in a throwaway repository shaped like this one."""

    def setUp(self) -> None:
        # Ignore the developer's own git configuration.
        environ = mock.patch.dict(os.environ, {"GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_NOSYSTEM": "1"})
        environ.start()
        self.addCleanup(environ.stop)
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)
        self.repo = self.tmp / "dafny"
        (self.repo / "Source").mkdir(parents=True)
        (self.repo / Release.NEWSFRAGMENTS_PATH).mkdir(parents=True)
        self.build_props = self.repo / "Source/Directory.Build.props"
        self.build_props.write_text(BUILD_PROPS, encoding="utf-8")
        self.release_notes = self.repo / "RELEASE_NOTES.md"
        self.release_notes.write_text(f"# Upcoming\n\n{Release.RELEASE_NOTES_MARKER}\n\n# 4.11.0\n",
                                      encoding="utf-8")
        self.write_note("README.md", "# Latest Dafny changes")
        self.write_note("1234.fix", "Fix the thing")

        git("init", "--quiet", "--initial-branch=master", cwd=self.repo)
        git("config", "user.name", "Dafny Test", cwd=self.repo)
        git("config", "user.email", "test@example.com", cwd=self.repo)
        self.commit("Initial commit (#1000)")
        self.origin = self.tmp / "origin.git"
        git("clone", "--quiet", "--bare", str(self.repo), str(self.origin), cwd=self.tmp)
        git("remote", "add", "origin", str(self.origin), cwd=self.repo)

        # `Release` resolves its paths against the working directory.
        self.addCleanup(os.chdir, os.getcwd())
        os.chdir(self.repo)

    def write_note(self, name: str, contents: str) -> None:
        (self.repo / Release.NEWSFRAGMENTS_PATH / name).write_text(contents + "\n", encoding="utf-8")

    def commit(self, message: str) -> None:
        git("add", "--all", cwd=self.repo)
        git("commit", "--quiet", f"--message={message}", cwd=self.repo)

    def offline(self) -> None:
        """Stub the steps that need the network."""
        for name in ("_head_up_to_date", "_no_release_blocking_issues", "_push_release_branch"):
            patcher = mock.patch.object(Release, name, return_value=True)
            patcher.start()
            self.addCleanup(patcher.stop)

    @staticmethod
    def main(*args: str) -> None:
        """Run the command line, restoring the `DRY_RUN` that it sets."""
        with mock.patch.object(sys, "argv", ["prepare_release.py", *args]), \
             mock.patch.object(prepare_release, "DRY_RUN", False):
            prepare_release.main()

    def test_misplaced_finds_notes_outside_docs_dev_news(self) -> None:
        misplaced = ["docs/dev/1234.feat", "docs/dev/news/old/1234.break",
                     "docs/news/1234.fix", "docs/news/feat.1234", "docs/news/fix.1234"]
        for path in [*misplaced, "Source/break.dfy"]:
            (self.repo / path).parent.mkdir(parents=True, exist_ok=True)
            (self.repo / path).write_text("A note.\n", encoding="utf-8")
        self.commit("Notes in the wrong places (#2000)")

        self.assertEqual(NewsFragments.misplaced(self.repo, Path(Release.NEWSFRAGMENTS_PATH)), misplaced)

    def test_prepare_commits_the_release_notes_on_a_release_branch(self) -> None:
        self.offline()
        Release("4.12.0", "master").prepare()

        self.assertEqual(git("branch", "--show-current", cwd=self.repo), "release-4.12.0")
        self.assertEqual(git("status", "--porcelain", cwd=self.repo), "")
        self.assertIn("<VersionPrefix>4.12.0</VersionPrefix>", self.build_props.read_text(encoding="utf-8"))
        self.assertEqual(self.release_notes.read_text(encoding="utf-8"),
                         f"# Upcoming\n\n{Release.RELEASE_NOTES_MARKER}\n\n# 4.12.0\n\n## Bug fixes\n\n"
                         "- Fix the thing (https://github.com/dafny-lang/dafny/pull/1234)\n\n# 4.11.0\n")
        self.assertEqual(os.listdir(Release.NEWSFRAGMENTS_PATH), ["README.md"])

    def test_prepare_refuses_a_note_outside_docs_dev_news(self) -> None:
        self.offline()
        (self.repo / "docs/news").mkdir()
        (self.repo / "docs/news/1235.fix").write_text("Fix a third thing\n", encoding="utf-8")
        self.commit("A misplaced note (#1235)")

        with self.assertRaises(prepare_release.CannotReleaseError):
            Release("4.12.0", "master").prepare()
        self.assertEqual(git("branch", "--show-current", cwd=self.repo), "master")

    def deep_tests(self, *runs: dict) -> mock.MagicMock:
        """Answer the query for the deep-test runs with `runs`, newest first."""
        response = io.BytesIO(json.dumps({"workflow_runs": list(runs)}).encode())
        patcher = mock.patch.object(prepare_release, "urlopen", return_value=response)
        self.addCleanup(patcher.stop)
        return patcher.start()

    def test_release_tags_only_a_branch_whose_deep_tests_passed(self) -> None:
        git("branch", "release-4.12.0", cwd=self.repo)
        git("push", "--quiet", "origin", "release-4.12.0", cwd=self.repo)
        git("commit", "--quiet", "--allow-empty", "--message=Not on the release branch", cwd=self.repo)
        tested = git("rev-parse", "release-4.12.0", cwd=self.repo)
        for runs in ([], [{"status": "in_progress", "conclusion": None, "html_url": "u"}],
                     [{"status": "completed", "conclusion": "failure", "html_url": "u"}]):
            urlopen = self.deep_tests(*runs)
            with self.assertRaises(prepare_release.CannotReleaseError):
                Release("4.12.0", "master").release()
            self.assertIn(f"head_sha={tested}&", urlopen.call_args.args[0])
        error = urllib.error.HTTPError("u", 403, "rate limit exceeded", {}, None)
        with mock.patch.object(prepare_release, "urlopen", side_effect=error), \
             self.assertRaises(prepare_release.CannotReleaseError):
            Release("4.12.0", "master").release()
        self.assertEqual(git("tag", cwd=self.repo), "")

        self.deep_tests({"status": "completed", "conclusion": "success", "html_url": "u"})
        with mock.patch.object(Release, "_push_release_tag"):
            Release("4.12.0", "master").release()
        self.assertEqual(git("rev-parse", "v4.12.0^{commit}", cwd=self.repo), tested)

    def test_repo_is_not_clean_with_an_uncommitted_note(self) -> None:
        (self.repo / "scratch.txt").write_text("Not a release note\n", encoding="utf-8")
        self.assertTrue(Release._is_repo_clean(), "an untracked file elsewhere")
        self.write_note("draft.fix", "Fix a thing nobody reviewed")
        self.assertFalse(Release._is_repo_clean(), "an untracked note")
        (self.repo / ".git/info/exclude").write_text("draft.fix\n", encoding="utf-8")
        self.assertFalse(Release._is_repo_clean(), "an ignored note")

    def test_render_puts_a_note_without_pr_number_last(self) -> None:
        self.write_note("999.fix", "Fix an older thing")
        self.write_note("0-unattributed.fix", "Fix another thing")
        self.commit("A commit without a PR number")

        self.assertEqual(NewsFragments.from_directory(Release.NEWSFRAGMENTS_PATH).render(),
                         "## Bug fixes\n\n"
                         "- Fix an older thing (https://github.com/dafny-lang/dafny/pull/999)\n\n"
                         "- Fix the thing (https://github.com/dafny-lang/dafny/pull/1234)\n\n"
                         "- Fix another thing")

    def test_no_release_tag_is_false_for_an_annotated_tag_here_or_on_origin(self) -> None:
        release = Release("4.12.0", "master")
        self.assertTrue(release._no_release_tag())
        git("tag", "--annotate", "--message=Dafny v4.12.0", "v4.12.0", cwd=self.repo)
        self.assertFalse(release._no_release_tag(), "here")
        git("push", "--quiet", "origin", "v4.12.0", cwd=self.repo)
        git("tag", "--delete", "v4.12.0", cwd=self.repo)
        self.assertFalse(release._no_release_tag(), "on origin")

    def test_head_up_to_date_fails_when_origin_cannot_be_reached(self) -> None:
        git("remote", "set-url", "origin", str(self.tmp / "no-such-repo"), cwd=self.repo)
        with self.assertRaises(subprocess.CalledProcessError):
            Release("4.12.0", "master")._head_up_to_date()

    def test_head_up_to_date_compares_head_with_the_same_branch_on_origin(self) -> None:
        release = Release("4.12.0", "master")
        self.assertTrue(release._head_up_to_date())

        self.write_note("1235.fix", "Fix a thing that is not pushed yet")
        self.commit("An unpushed commit (#1235)")
        self.assertFalse(release._head_up_to_date(), "ahead")

        git("push", "--quiet", "origin", "master", cwd=self.repo)
        git("reset", "--quiet", "--hard", "HEAD~1", cwd=self.repo)
        self.assertFalse(release._head_up_to_date(), "behind")

        git("checkout", "--quiet", "-b", "release-4.12.0", cwd=self.repo)
        with contextlib.redirect_stderr(io.StringIO()) as stderr:
            self.assertFalse(release._head_up_to_date(), "a release branch that lacks origin's master")
        self.assertEqual(stderr.getvalue(), "it must contain origin's `master`; ")
        git("merge", "--quiet", "--ff-only", git("rev-parse", "master", cwd=self.origin), cwd=self.repo)
        self.assertTrue(release._head_up_to_date(), "a release branch not pushed yet")
        git("checkout", "--quiet", "-b", "main-4.x", cwd=self.repo)
        self.assertFalse(release._head_up_to_date(), "another branch that origin lacks")
        git("checkout", "--quiet", "release-4.12.0", cwd=self.repo)
        git("branch", "release-4.12.0", "master~1", cwd=self.origin)
        self.assertFalse(release._head_up_to_date(), "a release branch that differs from origin's")

    def test_no_release_branch_is_false_for_a_branch_only_origin_has(self) -> None:
        git("branch", "release-4.12.0", cwd=self.origin)
        self.assertFalse(Release("4.12.0", "master")._no_release_branch())

    def test_pushing_the_release_branch_creates_but_never_overwrites_it(self) -> None:
        git("branch", "release-4.12.0", cwd=self.repo)
        release = Release("4.12.0", "master")
        release._push_release_branch()
        self.assertEqual(git("rev-parse", "--abbrev-ref", "release-4.12.0@{upstream}", cwd=self.repo),
                         "origin/release-4.12.0")

        fix = git("commit-tree", "HEAD^{tree}", "-p", "HEAD", "-m", "A colleague's fix", cwd=self.repo)
        git("push", "--quiet", str(self.origin), f"{fix}:refs/heads/release-4.12.0", cwd=self.repo)
        git("fetch", "--quiet", "origin", cwd=self.repo)  # So that even a `--force-with-lease` push would go through.
        with self.assertRaises(subprocess.CalledProcessError):
            release._push_release_branch()

    def test_release_tags_the_release_branch_only_as_origin_has_it(self) -> None:
        release = Release("4.12.0", "master")
        self.assertFalse(release._release_branch_matches_origin(), "neither has it")
        git("branch", "release-4.12.0", cwd=self.repo)
        self.assertFalse(release._release_branch_matches_origin(), "only this clone has it")
        git("push", "--quiet", "origin", "master:release-4.12.0", cwd=self.repo)
        untested = git("commit-tree", "HEAD^{tree}", "-p", "HEAD", "-m", "An untested fix", cwd=self.repo)
        git("branch", "--force", "release-4.12.0", untested, cwd=self.repo)
        self.assertFalse(release._release_branch_matches_origin(), "ahead")

        git("branch", "--force", "release-4.12.0", "master", cwd=self.repo)
        self.deep_tests({"status": "completed", "conclusion": "success", "html_url": "u"})
        # A fix pushed from another clone: origin moves, this clone's view of it does not.
        fix = git("commit-tree", "HEAD^{tree}", "-p", "HEAD", "-m", "A fix", cwd=self.repo)
        git("push", "--quiet", str(self.origin), f"{fix}:refs/heads/release-4.12.0", cwd=self.repo)
        with self.assertRaises(prepare_release.CannotReleaseError):
            release.release()

        git("branch", "--force", "release-4.12.0", fix, cwd=self.repo)
        release.release()
        self.assertEqual(git("rev-parse", "v4.12.0^{commit}", cwd=self.origin), fix)

    def test_dry_run_runs_only_the_checks(self) -> None:
        self.offline()
        refs = git("for-each-ref", cwd=self.repo)
        for action in ("prepare", "set-next-version"):
            with self.subTest(action), contextlib.redirect_stderr(io.StringIO()) as stderr:
                self.main("--dry-run", "4.12.0", action)

                self.assertTrue(stderr.getvalue().endswith("stopping before the first change.\n"), stderr.getvalue())
                self.assertEqual(git("for-each-ref", cwd=self.repo), refs)
                self.assertEqual(git("branch", "--show-current", cwd=self.repo), "master")
                self.assertEqual(git("status", "--porcelain", "--untracked-files=all", cwd=self.repo), "")
        git("branch", "release-4.12.0", cwd=self.repo)
        self.deep_tests({"status": "completed", "conclusion": "success", "html_url": "u"})
        with self.assertRaises(SystemExit):  # Origin has no release branch yet.
            self.main("--dry-run", "4.12.0", "release")
        git("push", "--quiet", "origin", "release-4.12.0", cwd=self.repo)
        self.main("--dry-run", "4.12.0", "release")
        self.assertEqual(git("tag", cwd=self.repo), "")

    def test_set_next_version_without_dry_run_writes(self) -> None:
        self.main("4.12.0", "set-next-version")
        self.assertIn("<VersionPrefix>4.12.0</VersionPrefix>", self.build_props.read_text(encoding="utf-8"))

def load_tests(loader, tests, ignore):  # pylint: disable=unused-argument
    tests.addTests(doctest.DocTestSuite(prepare_release))
    return tests

if __name__ == "__main__":
    unittest.main()
