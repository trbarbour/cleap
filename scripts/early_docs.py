#!/usr/bin/env python3
"""A measurement, and no part of CI's rules: could an early build have served a run whose tree differs in documentation?

CB3 (doc/CHECKS.md) lets a run take an early build of the very tree under test. This script asks, of an early build that
the rule turned away, what a wider rule would have said (doc/integration/EARLY-DOCS.md; the reviews in PRs 432 and 435).
Nothing in CI or in the queue reads its answer.

`refusal` is the rule that is measured. It judges the complete difference of two trees, as git lists it: every path that
was added, deleted or changed, with both modes, and a move as a deletion and an addition. What a path is, the one policy
says (scripts/change_routes.py).

Usage:
    early_docs.py compare EARLY TESTED [--change BASE]   two commits; BASE: what the change under test is merged into
    early_docs.py outputs FIRST SECOND                   two files of `lake build -o`: the same inputs, the same outputs?
    early_docs.py --self-test
"""
from __future__ import annotations

import argparse
import re
import subprocess
import sys
import tempfile
from collections.abc import Callable, Iterable
from dataclasses import dataclass
from pathlib import Path
from typing import Final

import change_routes

ABSENT: Final = "000000"
PLAIN: Final = "100644"      # a file that isn't executable; a link is 120000, another repository's commit 160000


@dataclass(frozen=True)
class Change:
    """One path of the difference; the mode ABSENT on the side that doesn't have it."""
    path: str
    before: str
    after: str

    def __post_init__(self) -> None:
        assert self.path and re.fullmatch(r"[0-7]{6}", self.before) and re.fullmatch(r"[0-7]{6}", self.after), self
        assert (self.before, self.after) != (ABSENT, ABSENT), self


def parse(raw: str) -> tuple[Change, ...]:
    """The output of `git diff --raw -z --no-renames`. Anything else is an error, never a shorter list."""
    if not raw:
        return ()
    fields = raw.split("\0")
    if fields.pop() != "" or len(fields) % 2:
        raise ValueError("a difference that is cut short")
    out: list[Change] = []
    for head, path in zip(fields[::2], fields[1::2]):
        m = re.fullmatch(r":([0-7]{6}) ([0-7]{6}) [0-9a-f]+ [0-9a-f]+ [ADMT]", head)
        if m is None:
            raise ValueError(f"not a line of the difference: {head!r}")
        out.append(Change(path, m.group(1), m.group(2)))
    return tuple(out)


def git(*args: str, cwd: str | None = None) -> str:
    return subprocess.run(["git", *args], capture_output=True, text=True, check=True, cwd=cwd).stdout


def difference(a: str, b: str, cwd: str | None = None) -> tuple[Change, ...]:
    """Of two whole trees. No setting of the user or the repository may hide a path of it."""
    return parse(git("diff", "--raw", "-z", "--no-renames", "--no-abbrev", "--no-ext-diff", "--ignore-submodules=none",
                     a, b, "--", cwd=cwd))


def refusal(diff: Iterable[Change], own: Iterable[Change]) -> str | None:
    """Why a build of the one tree can't stand for a build of the other; None: they differ in documentation only.
    `own`: the change under test. The policy that judges is in the tree that is judged, so a change to the policy or to a
    workflow gets no use of it (as in ci.yml's job `changes`)."""
    for c in diff:
        kind = change_routes.kind_of(c.path)
        if kind != "docs":
            return f"{c.path} differs, which is {kind}"
        if not {c.before, c.after} <= {ABSENT, PLAIN}:
            return f"{c.path} isn't a plain file on both sides ({c.before}, {c.after})"
    for c in own:
        if change_routes.kind_of(c.path) in ("shared", "unknown"):
            return f"the change under test touches {c.path}"
    return None


def compare(early: str, tested: str, base: str | None) -> int:
    diff = difference(early, tested)
    own = difference(base, tested) if base is not None else ()
    why = refusal(diff, own)
    for c in diff:
        print(f"{c.before} {c.after} {change_routes.kind_of(c.path):8}{c.path!r}")
    print(f"{len(diff)} paths differ; " + (f"refused: {why}" if why else "documentation only" if diff else "the same tree"))
    return 0 if why is None else 1


def outputs(first: str, second: str) -> int:
    """Lake writes one line for each item built or fetched: the hash of its inputs, and its outputs by their hashes."""
    a, b = (frozenset(Path(p).read_text(encoding="utf-8").splitlines()) for p in (first, second))
    assert a and b, "an empty list of outputs"
    print(f"{len(a)} and {len(b)} entries, {len(a & b)} the same")
    for name, extra in (("first", a - b), ("second", b - a)):
        for line in sorted(extra)[:5]:
            print(f"only in the {name}: {line[:300]}")
    return 0 if a == b else 1


# ---------------------------------------------------------------------------------------------------------------

def self_test() -> int:
    """Real commits: each difference is made in a repository and read back from it."""
    with tempfile.TemporaryDirectory() as d:
        root = Path(d)
        git("init", "-q", cwd=d)

        def put(path: str, text: str) -> None:
            (root / path).parent.mkdir(parents=True, exist_ok=True)
            (root / path).write_text(text)

        def commit() -> str:
            git("add", "-A", cwd=d)
            git("-c", "user.name=t", "-c", "user.email=t@t", "-c", "commit.gpgsign=false", "commit", "-qm", "x",
                "--allow-empty", cwd=d)
            return git("rev-parse", "HEAD", cwd=d).strip()

        body = "a line that makes git see the same file\n" * 20
        for p in ("Cleap/A.lean", "doc/D.md", "doc/E.md", "README.md", "scripts/c.py", "lean-toolchain", "lakefile.toml",
                  "lake-manifest.json", ".github/workflows/ci.yml", "agda/src/B.agda", ".gitattributes"):
            put(p, p + "\n" + body)
        start = commit()

        def move(a: str, b: str) -> Callable[[], None]:
            def step() -> None:
                (root / b).parent.mkdir(parents=True, exist_ok=True)
                (root / a).rename(root / b)
            return step

        def link() -> None:
            (root / "doc/E.md").unlink()
            (root / "doc/E.md").symlink_to("../Cleap/A.lean")

        def commit_of_another() -> None:
            git("update-index", "--add", "--cacheinfo", f"160000,{start},doc/sub.md", cwd=d)
            (root / "doc/sub.md").mkdir()      # an empty directory: git keeps the entry

        edit: Callable[[str], Callable[[], None]] = lambda p: lambda: put(p, "other\n")
        good: tuple[tuple[str, Callable[[], None], int], ...] = (
            ("nothing", lambda: None, 0),
            ("a document edited", edit("doc/D.md"), 1),
            ("a document added", edit("doc/reports/N.md"), 1),
            ("a document deleted", (root / "doc/E.md").unlink, 1),
            ("a document moved", move("doc/D.md", "doc/old/D.md"), 2),
            ("Markdown at the root", edit("README.md"), 1),
            ("an unusual name", edit('doc/quoted "x"\n é.md'), 1),
        )
        bad: tuple[tuple[str, Callable[[], None], str], ...] = (
            ("a source edited", edit("Cleap/A.lean"), "Cleap/A.lean differs, which is lean"),
            ("a source added", edit("Cleap/N.lean"), "Cleap/N.lean differs"),
            ("a source deleted", (root / "Cleap/A.lean").unlink, "Cleap/A.lean differs"),
            ("a source moved into doc/", move("Cleap/A.lean", "doc/A.md"), "Cleap/A.lean differs"),
            ("a document moved among the sources", move("doc/D.md", "Cleap/D.md"), "Cleap/D.md differs"),
            ("a script moved into doc/", move("scripts/c.py", "doc/c.md"), "scripts/c.py differs"),
            ("the pin", edit("lean-toolchain"), "lean-toolchain differs"),
            ("the pin deleted", (root / "lean-toolchain").unlink, "lean-toolchain differs"),
            ("the build file", edit("lakefile.toml"), "lakefile.toml differs"),
            ("the manifest", edit("lake-manifest.json"), "lake-manifest.json differs"),
            ("a workflow", edit(".github/workflows/ci.yml"), "which is shared"),
            ("this very policy", edit("scripts/change_routes.py"), "which is shared"),
            ("Agda", edit("agda/src/B.agda"), "which is agda"),
            ("git's own settings", edit(".gitattributes"), "which is unknown"),
            ("a new file at the root", edit("flake.nix"), "which is unknown"),
            ("a program in doc/", edit("doc/run.sh"), "which is unknown"),
            ("a Lean file in doc/", edit("doc/X.lean"), "which is unknown"),
            ("a literate source in doc/", edit("doc/X.lagda.md"), "which is unknown"),
            ("a document made executable", lambda: (root / "doc/D.md").chmod(0o755), "isn't a plain file"),
            ("a document that became a link", link, "isn't a plain file"),
            ("another repository's commit under doc/", commit_of_another, "isn't a plain file"),
        )

        def made(step: Callable[[], None]) -> tuple[Change, ...]:
            git("reset", "-q", "--hard", start, cwd=d)
            git("clean", "-qfdx", cwd=d)
            git("config", "diff.renames", "copies", cwd=d)     # a user's setting that would name one side of a move
            step()
            return difference(start, commit(), cwd=d)

        for name, step, n in good:
            diff = made(step)
            assert len(diff) == n and refusal(diff, ()) is None, (name, diff)
            back = tuple(Change(c.path, c.after, c.before) for c in diff)
            assert refusal(back, ()) is None, name
        for name, step, want in bad:
            diff = made(step)
            why = refusal(diff, ())
            assert why is not None and want in why, (name, diff, why)
            assert refusal(tuple(Change(c.path, c.after, c.before) for c in diff), ()) is not None, name   # the other way round
            # One such path among many documents is found wherever it stands.
            docs = tuple(Change(f"doc/{i}.md", PLAIN, PLAIN) for i in range(3))
            assert refusal(docs + diff, ()) is not None and refusal(diff + docs, ()) is not None, name
        # The change under test: code is what an early build is for; the policy and the workflows are not.
        doc = (Change("doc/D.md", PLAIN, PLAIN),)
        assert refusal(doc, (Change("Cleap/A.lean", PLAIN, PLAIN),)) is None
        for p in ("scripts/change_routes.py", ".github/workflows/ci.yml", "flake.nix"):
            assert refusal(doc, (Change(p, PLAIN, PLAIN),)) == f"the change under test touches {p}"
    for raw in (":100644 100644 aa bb M\0doc/D.md", ":100644 100644 aa bb M\0", "x\0doc/D.md\0", ":100644 100644 aa bb R100\0a\0b\0"):
        try:
            parse(raw)
        except ValueError:
            continue
        raise AssertionError(f"read as a whole difference: {raw!r}")
    print(f"early_docs: self-test ok ({len(good)} differences accepted, {len(bad)} refused)")
    return 0


def main(argv: list[str]) -> int:
    if argv == ["--self-test"]:
        return self_test()
    ap = argparse.ArgumentParser(prog="early_docs.py")
    sub = ap.add_subparsers(dest="command", required=True)
    c = sub.add_parser("compare")
    c.add_argument("early")
    c.add_argument("tested")
    c.add_argument("--change", default=None)
    o = sub.add_parser("outputs")
    o.add_argument("first")
    o.add_argument("second")
    args = ap.parse_args(argv)
    return compare(args.early, args.tested, args.change) if args.command == "compare" else outputs(args.first, args.second)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
