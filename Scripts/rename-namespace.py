#!/usr/bin/env python3
"""Rename Dafny's .NET namespace Microsoft.Dafny to Dafny, and every Microsoft.Dafny.X below it to Dafny.X, in
the git-tracked text files of REPO.

usage: rename-namespace.py REPO

Inside namespace Microsoft.Dafny, Boogie.X and BaseTypes.X name Microsoft.Boogie.X and Microsoft.BaseTypes.X
through the enclosing namespace Microsoft; elsewhere, Boogie is Boogie's top-level namespace. So a C# file whose
code uses them gets `using Boogie = Microsoft.Boogie;` (and the like) inside its namespace declaration, which C#
searches first; a `using` there that names them spells them out, and so does the Coco grammar.

The C# generated from DafnyCore's Dafny code aliases Dafny to DafnyRuntime's namespace, and the parser has a method
named Dafny, so the generated code, the externs it comes from and the grammar name Dafny's own namespace as
global::Dafny.

The script is idempotent: merge-namespace-rename.py reruns it on a branch that merges the rename.
"""
import pathlib
import re
import subprocess
import sys

namespace = re.compile(r"(?<![\w.])Microsoft\.Dafny(?!\w)")
qualified = re.compile(r"(?<![\w.:])Microsoft\.Dafny\.")
declares = re.compile(r"^\ufeff?\s*namespace\s+(Microsoft\.)?Dafny(?!\w)", re.MULTILINE)
siblings = re.compile(r"(?<![\w.:@])(Boogie|BaseTypes)\.(?=[A-Za-z_])")
sibling_usings = re.compile(r"(?<![\w.])using(\s+(?:static\s+)?(?:\w+\s*=\s*)?)(Boogie|BaseTypes)(?=\s*[.;])")
namespace_line = re.compile(r"^\ufeff?([ \t]*)namespace\s+[\w.]+\s*(;|\{)[ \t]*(\r?\n)", re.MULTILINE)
# Comments, strings and chars, roughly: the holes of an interpolated string count as string.
literal = re.compile(r"""//[^\n]*|/\*.*?\*/|("{3,}).*?\1|(?:@\$*|\$+@)"(?:[^"]|"")*"|"(?:[^"\\\n]|\\.)*"|'(?:[^'\\\n]|\\.)*'""",
                     re.S)
# Where the code of the files that generate the parser and the scanner enters their namespace.
generators = {"Source/DafnyCore/Dafny.atg": re.compile(r"^COMPILER\b", re.MULTILINE),
              "Source/DafnyCore/Coco/Parser.frame": re.compile(r"-->namespace"),
              "Source/DafnyCore/Coco/Scanner.frame": re.compile(r"-->namespace")}
excluded = {
    # A user program that declares its own C# namespace Microsoft.Dafny.
    "Source/IntegrationTests/TestFiles/LitTests/LitTest/git-issues/git-issue-1199.dfy",
    "Source/IntegrationTests/TestFiles/LitTests/LitTest/git-issues/git-issue-1199-extern.cs",
    # Names the Dafny module Microsoft.Dafny.Formatting, whose C# namespace is Formatting.
    "Source/DafnyCore/AST/Formatting.dfy",
    # Release notes, here and in docs/dev/news/, quote the names that their changes saw.
    "RELEASE_NOTES.md",
    "Scripts/rename-namespace.py",
    "Scripts/merge-namespace-rename.py",
}
excluded_prefixes = ("docs/dev/news/",)
# Misspellings of the old names, which the rename corrects: msbuild.yml's coverage filter names one class with the
# namespace twice, and --plugin's help puts Rewriter in Microsoft.Dafny.Plugin.
misspelled = {"Microsoft.Dafny.Microsoft.Dafny.": "Microsoft.Dafny.",
              "Microsoft.Dafny.Plugin.Rewriter": "Microsoft.Dafny.Plugins.Rewriter"}


def code_segments(text):
    """Split C# text into (is_code, segment) pairs."""
    segments, start = [], 0
    for m in literal.finditer(text):
        segments += [(True, text[start:m.start()]), (False, m.group(0))]
        start = m.end()
    return segments + [(True, text[start:])]


def masked(text):
    """TEXT with its comments, strings and chars blanked out, at the same positions."""
    return literal.sub(lambda m: re.sub(r"[^\n]", " ", m.group(0)), text)


def spell_out_relative_names(name, text):
    """Spell out, in the code inside the file's namespace declarations, the names that resolve relative to
    Microsoft."""
    m = (generators[name] if name in generators else declares).search(masked(text))
    if not m:
        return text
    head, body = text[:m.start()], text[m.start():]

    def fix(segment):
        if name in generators:
            segment = siblings.sub(r"Microsoft.\1.", segment)
        return sibling_usings.sub(r"using\1Microsoft.\2", segment)

    body = "".join(fix(seg) if code else seg for code, seg in code_segments(body))
    if name not in generators:
        code = masked(body)
        used = {u.group(1) for u in siblings.finditer(code)}
        aliases = [f"using {n} = Microsoft.{n};" for n in ("Boogie", "BaseTypes")
                   if n in used and not re.search(rf"^\s*using\s+{n}\s*=", code, re.M)]
        ns = namespace_line.search(code)
        if aliases and ns:
            indent, kind, nl = ns.group(1), ns.group(2), ns.group(3)
            lines = "".join(f"{indent}{'  ' if kind == '{' else ''}{a}{nl}" for a in aliases)
            body = body[:ns.end()] + (nl + lines if kind == ";" else lines) + body[ns.end():]
    return head + body


def rename_text(name, text):
    """The renamed text of the git-tracked file NAME, or TEXT itself if the rename does not touch it."""
    if name in excluded or name.startswith(excluded_prefixes):
        return text
    if name in generators or name.endswith(".cs"):
        text = spell_out_relative_names(name, text)
    if "/GeneratedFromDafny/" in name:
        text = qualified.sub("global::Dafny.", text)
    elif name.endswith(".dfy"):
        text = re.sub(r'(\{:extern\s+")Microsoft\.Dafny(?!\w)', r"\1global::Dafny", text)
    elif name in generators and name.endswith(".atg"):
        m = generators[name].search(text)
        if m:
            text = text[:m.start()] + qualified.sub("global::Dafny.", text[m.start():])
    for wrong, right in misspelled.items():
        text = text.replace(wrong, right)
    return namespace.sub("Dafny", text)


def main():
    top = subprocess.run(["git", "-C", sys.argv[1], "rev-parse", "--show-toplevel"], capture_output=True, text=True)
    if top.returncode != 0:
        sys.exit(f"rename-namespace.py: {sys.argv[1]} is not in a git repository")
    repo = pathlib.Path(top.stdout.strip())
    # Every file the rename can touch names Microsoft.Dafny or one of the relative names.
    grep = subprocess.run(["git", "-C", str(repo), "grep", "-l", "-z", "-I", "-F",
                           "-e", "Microsoft.Dafny", "-e", "Boogie", "-e", "BaseTypes"], capture_output=True)
    if grep.returncode not in (0, 1):  # 1: no file matches
        sys.exit(f"rename-namespace.py: git grep failed:\n{grep.stderr.decode()}")
    listed = grep.stdout.decode().split("\0")
    changed = 0
    for name in sorted(n for n in listed if n):
        path = repo / name
        with open(path, encoding="utf-8", newline="") as f:
            text = f.read()
        renamed = rename_text(name, text)
        if renamed != text:
            with open(path, "w", encoding="utf-8", newline="") as f:
                f.write(renamed)
            changed += 1
            print(name)
    print(f"{changed} files changed", file=sys.stderr)


if __name__ == "__main__":
    main()
