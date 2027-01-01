#!/usr/bin/env python3
"""Step LU10: how the desk of `FIX.md` says that an input has to change, at many inputs, each line against all ways to spend the grant.

    repairs.py > FILE    # asks Lean, writes one line for each request, and fails if a line is wrong

It needs the build that the page has. The desk is the one of `scripts/lu9/CHOICE.md`."""

from __future__ import annotations

import random
import re
import subprocess
import sys
import tempfile
from collections import Counter
from pathlib import Path
from typing import Literal

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
sys.path[:0] = [str(ROOT / "scripts/lu8"), str(ROOT / "scripts/lu9")]

from session import longest  # noqa: E402
from sweep import query  # noqa: E402

Input = Literal["hours", "grant"]
MARK = "@@ "
FAR = 6000
"""No grant above this is tried. A line that says more about the grant than this can show is counted as wrong."""
LONGEST = [longest(g) for g in range(FAR)]


def requests() -> list[tuple[int, int, Input]]:
    """The inputs of the page, a small grid, and larger ones by lot, all without a plan."""
    lot = random.Random(10)
    large = [(h, g) for g in range(2500, 4600, 5) for h in range(100, 215, 5) if LONGEST[g] < h <= g // 20]
    small = [(h, g) for h in (8, 20, 40) for g in range(100, 1100, 90) if LONGEST[g] < h]
    chosen = [(20, 500), (130, 2870), (201, 4345), (160, 3435), (40, 1000), *small, *lot.sample(large, 40)]
    names: tuple[Input, Input] = ("hours", "grant")
    return [(h, g, x) for h, g in chosen for x in names]


def works(hours: int, grant: int) -> bool:
    return hours <= LONGEST[grant]


def short(line: str) -> str:
    """The line without the reasons in brackets after an open number: they have semicolons and numbers of their own (step M198A)."""
    out, rest = "", line
    while m := re.search(r" is open [^(;]*\(", rest):
        depth, end = 1, m.end()
        while depth:
            depth += {"(": 1, ")": -1}.get(rest[end], 0)
            end += 1
        out, rest = out + rest[: m.end() - 2], rest[end:]
    return out + rest


def right(line: str, hours: int, grant: int, x: Input) -> bool:
    """Every part of the line, against all numbers of the input on that side."""
    today = hours if x == "hours" else grant

    def good(n: int) -> bool:
        return works(n, grant) if x == "hours" else works(hours, n)

    # More hours never help, so for them one number above is enough to look at.
    above = [n for n in range(today + 1, today + 2 if x == "hours" else FAR) if good(n)]
    below = [n for n in range(today) if good(n)]
    said = {"more": False, "less": False}
    for part in short(line).split("; "):
        if part.startswith("no number helps"):
            return not above and not below
        side = "less" if " less " in part else "more"
        nearest = (min(above) if above else None) if side == "more" else (max(below) if below else None)
        said[side] = True
        numbers = re.findall(r"(exactly |at least |)(\d+) (?:more|less) is (?:enough|needed) \((\d+)\)", part)
        if not numbers and "undecided" not in part:
            return False
        for word, size, n in numbers:
            k = int(n)
            if k != (today + int(size) if side == "more" else today - int(size)):
                return False
            nearer = nearest is not None and abs(nearest - today) < abs(k - today)
            if word != "at least " and not good(k):
                return False
            if word and nearer:
                return False
    return (said["more"] or not above) and (said["less"] or not below)


def controls() -> None:
    """The check tells a right line from wrong ones."""
    assert short("since alternative 1 of 2 is open from 5 on (asked up to 6, its limits (4 steps; 2 facts); beyond 6 not) and it is open at 4 (x); more") == "since alternative 1 of 2 is open from 5 on and it is open at 4; more"
    good = "exactly 5 more is enough (1005), by alternative 1 of 2; exactly 5 less is enough (995), by alternative 1 of 2"
    assert right(good, 40, 1000, "grant")
    for bad in (
        "exactly 5 less is enough (1005); exactly 5 more is enough (995)",
        good.replace("5 more", "6 more"),
        "exactly 10 more is enough (1010); exactly 5 less is enough (995)",
        good.split("; ")[0],
        "at least 6 more is needed (1006), and whether that is enough is undecided; exactly 5 less is enough (995)",
        "no number helps while the other inputs stay as they are",
        "another reply",
    ):
        assert not right(bad, 40, 1000, "grant"), bad


def main() -> int:
    controls()
    asked = requests()
    text = query() + "".join(
        f'#eval IO.println "{MARK}{h} {g} {x}"\n#logic_neg_find (changing := {x}) desk.replyAny (Request.any (desk.input (hours := {h}) (grant := {g}))) run\n'
        for h, g, x in asked
    )
    with tempfile.TemporaryDirectory() as d:
        file = Path(d) / "Sweep.lean"
        file.write_text(text)
        out = subprocess.run(["lake", "env", "lean", str(file)], cwd=ROOT, stdout=subprocess.PIPE, text=True, check=False).stdout
    said = [part.split("\n", 1) for part in out.split(MARK)[1:]]
    assert [s[0] for s in said] == [f"{h} {g} {x}" for h, g, x in asked], "a request without a reply"
    kinds: Counter[str] = Counter()
    wrong = 0
    for (h, g, x), (_, reply) in zip(asked, said):
        found = re.search(rf"^{x}: (.*)$", reply, re.M)
        assert found and reply.startswith("no result at this input"), reply
        line = found[1]
        ok = right(line, h, g, x)
        wrong += not ok
        # `is enough` and `is needed` in one line are one kind: enough, and perhaps not the least.
        kinds["no number helps" if line.startswith("no number") else "exact" if "undecided" not in line else "enough, a nearer one open" if "less is enough" in line or "more is enough" in line else "needed, open whether enough"] += 1
        print(f"{h:4} hours {g:5} euros, {x}  {'ok   ' if ok else 'WRONG'}  {line}")
    print(f"{len(asked)} requests, {wrong} wrong: " + ", ".join(f"{n} {k}" for k, n in sorted(kinds.items())))
    return int(wrong > 0)


if __name__ == "__main__":
    sys.exit(main())
