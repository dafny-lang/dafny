#!/usr/bin/env python3
"""Bring the current branch across the commit that renamed the Microsoft.Dafny namespace.

usage: git show REF:Scripts/merge-namespace-rename.py | python3 - REF   (at the root of a clean checkout of the branch)

REF is the rename commit or a later one, such as origin/master. The script
1. merges the rename's parent; if that merge fails, it stops so that you finish it, and then you run the script again;
2. merges the rename itself, taking this branch's side of every conflict and keeping this branch's deletions: with its
   parent merged, every conflict left is the rename's, so this branch's side is the right content with the old names;
3. runs the rename's rename-namespace.py over the result, which gives that content the new names, and commits the merge.
Merge REF itself as usual afterwards.
"""
import os
import subprocess
import sys
import tempfile

SCRIPT = "Scripts/rename-namespace.py"


def git(*args, check=True):
    p = subprocess.run(["git", *args], capture_output=True, text=True)
    if check and p.returncode != 0:
        sys.exit(f"git {' '.join(args)} failed:\n{p.stdout}{p.stderr}")
    return p


def main():
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    ref = git("rev-parse", "--verify", sys.argv[1] + "^{commit}").stdout.strip()
    # Merging a later commit with -X ours would drop its changes, so find the rename itself.
    rename = git("log", "--diff-filter=A", "--format=%H", "-1", ref, "--", SCRIPT).stdout.strip()
    if not rename:
        sys.exit(f"merge-namespace-rename.py: {sys.argv[1]} does not contain the rename")
    parent = git("rev-parse", rename + "^").stdout.strip()
    if git("status", "--porcelain", "--untracked-files=no").stdout.strip():
        sys.exit("merge-namespace-rename.py: commit or stash your changes first")
    if git("merge-base", "--is-ancestor", rename, "HEAD", check=False).returncode == 0:
        sys.exit("merge-namespace-rename.py: this branch already contains the rename")

    if git("merge-base", "--is-ancestor", parent, "HEAD", check=False).returncode != 0:
        merged = git("merge", "--no-edit", "--ff", parent, check=False)
        if merged.returncode != 0:
            sys.exit(f"merge-namespace-rename.py: merging the rename's parent failed; finish that merge yourself and "
                     f"run this script again:\n{merged.stdout}{merged.stderr}")

    merged = git("merge", "--no-ff", "--no-commit", "-X", "ours", rename, check=False)
    if git("rev-parse", "-q", "--verify", "MERGE_HEAD", check=False).returncode != 0:
        sys.exit(f"merge-namespace-rename.py: merging the rename failed:\n{merged.stdout}{merged.stderr}")
    for path in filter(None, git("diff", "-z", "--name-only", "--diff-filter=U").stdout.split("\0")):
        stages = {line.split()[2] for line in git("ls-files", "-u", "--", path).stdout.splitlines()}
        if stages != {"1", "3"}:
            sys.exit(f"merge-namespace-rename.py: {path} still conflicts; resolve it, then run the rename script "
                     "and commit the merge")
        git("rm", "-q", "--", path)  # this branch deleted it; the rename only edited it

    root = git("rev-parse", "--show-toplevel").stdout.strip()
    with tempfile.TemporaryDirectory() as tmp:
        script = os.path.join(tmp, "rename-namespace.py")
        with open(script, "w", encoding="utf-8") as f:
            f.write(git("show", f"{rename}:{SCRIPT}").stdout)
        subprocess.run([sys.executable, "-I", script, root], check=True)
    git("add", "-u")
    git("commit", "--no-edit")
    print(f"merged the rename {rename[:10]}; build the branch" + (f", then merge {sys.argv[1]}" if ref != rename else ""))


if __name__ == "__main__":
    main()
