#!/usr/bin/env python3
"""Step I32: checks `drivers.tsv` against the scripts of the repository, and prints which setting each of them gets.

    scripts/i32/inventory.py [--ref REF]

Prints the table with the option in force, taken from `settings.tsv`. It fails if a tracked script starts Lean and has
no line, or has a line and doesn't start Lean, or if a line names a way to start Lean that `probe.py` didn't try, or a
case that `drivers.py` doesn't have. `--ref` looks at another commit, such as `origin/main` or the head of an open pull
request, and prints only the scripts there that have no line. Needs no Lean.

It reads text, so it can miss a command that is put together in another way.
"""

import argparse
import io
import re
import subprocess
import sys
import tarfile
from collections import Counter
from collections.abc import Mapping
from dataclasses import dataclass
from pathlib import Path
from typing import Final

import drivers

HERE: Final = Path(__file__).resolve().parent
ROOT: Final = HERE.parent.parent
#: A script that starts Lean on a file: through Lake, from Python, or from the shell. `--version` and the like compile nothing.
LAUNCH: Final = re.compile(r"""
      \b lake \s (?: -q \s )? (?: env \s )? lean \s
    | "lake", \s (?: "env", \s )? "lean",
    | (?: \[ | run\( | run\(version,\ ) "lean", \s (?: f?"--(?!print-prefix|version|short-version|githash) | str\( )
    | (?: ^ | [ (] ) lean \s (?: -- (?!version|print-prefix) | -[oR]\ | "\$ )
    """, re.X | re.M)
#: The two programs that Lake builds with the root's own settings, and that are timed.
BENCH: Final = re.compile(r"^lake build bench", re.M)
EFFECTS: Final = ("measured", "own code", "none", "unknown")
#: What `drivers.py` leaves out of its cases says how it was found instead.
BY_HAND: Final = ("by text", "by hand", "census by hand", "built", "section", "needs", "sets both", "--deps-json")


@dataclass(frozen=True)
class Line:
    file: str
    way: str        # a way of `settings.tsv`, or `none` for a script that compiles nothing
    runs: str
    effect: str     # what the option changes: what is measured, only the script's own code, or nothing that was found
    evidence: str
    rerun: str


def starts(ref: str) -> frozenset[str]:
    """The scripts of a commit that start Lean, and the projects under scripts/ that Lake builds."""
    packed = subprocess.run(["git", "archive", ref, "scripts", ".github"], cwd=ROOT, check=True, capture_output=True).stdout
    found = set()
    with tarfile.open(fileobj=io.BytesIO(packed)) as tree:
        for f in tree:
            if f.name.startswith("scripts/i32/") or not f.name.endswith((".sh", ".py", ".lean", ".yml", "/lakefile.toml")):
                continue
            if (content := tree.extractfile(f)) is None:
                continue
            text = content.read().decode("utf-8")
            if f.name.endswith("/lakefile.toml") or LAUNCH.search(text) or BENCH.search(text):
                found.add(f.name)
    return frozenset(found)


def lines() -> tuple[Line, ...]:
    rows = [r.split("\t") for r in (HERE / "drivers.tsv").read_text(encoding="utf-8").splitlines()[1:]]
    return tuple(Line(*r) for r in rows)


def settings() -> Mapping[str, str]:
    rows = [r.split("\t") for r in (HERE / "settings.tsv").read_text(encoding="utf-8").splitlines()[1:]]
    return {r[0]: r[3] for r in rows} | {"none": "nothing is compiled"}


def faults(table: tuple[Line, ...], found: frozenset[str], known: Mapping[str, str]) -> list[str]:
    cases = {c.name for c in drivers.CASES}
    listed = Counter(t.file for t in table)
    out = [f"{f}: starts Lean and has no line" for f in sorted(found - set(listed))]
    out += [f"{f}: has a line and doesn't start Lean" for f in sorted(set(listed) - found)]
    out += [f"{f}: {n} lines" for f, n in listed.items() if n > 1]
    for t in table:
        if t.way not in known:
            out.append(f"{t.file}: `{t.way}` isn't in settings.tsv")
        if t.effect not in EFFECTS:
            out.append(f"{t.file}: `{t.effect}` isn't one of {', '.join(EFFECTS)}")
        if not t.evidence.startswith(BY_HAND) and not set(t.evidence.removesuffix(", and by hand").split(", ")) <= cases:
            out.append(f"{t.file}: `{t.evidence}` isn't a case of drivers.py")
        if t.effect != "measured" and t.rerun != "no":
            out.append(f"{t.file}: a rerun, and nothing that is measured changes")
    return out


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--ref")
    args = parser.parse_args()
    table, known = lines(), settings()
    if args.ref:
        for f in sorted(starts(args.ref) - {t.file for t in table}):
            print(f)
        return
    if wrong := faults(table, starts("HEAD"), known):
        sys.exit("\n".join(["inventory:", *wrong]))
    print("\t".join(("file", "way", "option in force", "what it runs", "what the option changes", "evidence", "rerun")))
    for t in table:
        print("\t".join((t.file, t.way, known[t.way], t.runs, t.effect, t.evidence, t.rerun)))


if __name__ == "__main__":
    main()
