#!/usr/bin/env python3
"""Step LU6: the tutorial `TRY.md` and the answers of its exercise, checked and turned into a patch.

    check.py replies          # runs every block in the printed order, in a scratch directory, and compares each printed reply
    check.py plans            # the same questions without Lean, by trying all plans
    check.py patch > FILE     # the change to doc/TUTORIAL.md: the sections of TRY.md after the set-up, before "Where to go next"

`replies` needs `lake build Cleap.Bridge.NegFind Cleap.Bridge.GraphGenPair Cleap.Bridge.NegTableGen` first, which the set-up has.
The clone and the first build of the set-up are left out: a rehearsal from nothing is described in doc/reports/REPORT-LU6.md."""

from __future__ import annotations

import difflib
import re
import subprocess
import sys
from collections.abc import Iterator
from itertools import product
from pathlib import Path
from typing import NamedTuple

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
SETUP, SECTION = "<!-- set-up -->\n", "<!-- section -->\n"
NEXT = "## Where to go next\n"


class Block(NamedTuple):
    kind: str
    text: str


def blocks(text: str) -> list[Block]:
    found = [Block(k, t) for k, t in re.findall(r"^```(\w+)\n(.*?)^```$", text, re.M | re.S)]
    assert text.count("\n```") == 2 * len(found), "a block without a kind"
    return found


def parts() -> tuple[str, str, str]:
    """The introduction, the set-up and the sections."""
    before, rest = (HERE / "TRY.md").read_text().split(SETUP)
    setup, section = rest.split(SECTION)
    return before, setup, section


def replies() -> None:
    """One shell for all blocks, as a reader has it. After each shell block come the replies that the reader should see."""
    _, setup, section = parts()
    scratch = blocks(setup)[1:]
    assert [b.kind for b in scratch] == ["sh"] and "mktemp" in scratch[0].text
    every = [*scratch, *blocks(section), *blocks((HERE / "ANSWERS.md").read_text())]
    mark = "=== end of block ==="
    script = "set -euo pipefail\ntrap 'rm -r \"$work\"' EXIT\n" + "".join(f"{b.text}echo '{mark}'\n" for b in every if b.kind == "sh")
    run = subprocess.run(["bash", "-c", script], cwd=ROOT, capture_output=True, text=True, check=False)
    if run.returncode:
        sys.exit(f"a block failed:\n{run.stdout[-3000:]}\n{run.stderr[-3000:]}")
    said = iter(run.stdout.split(mark + "\n"))
    now, bad, seen = "", 0, 0
    for b in every:
        if b.kind == "sh":
            now = next(said)
            assert "error" not in now, now[-3000:]
            continue
        assert b.kind == "text", b.kind
        seen += 1
        at = now.find(b.text.rstrip("\n"))
        if at < 0:
            bad += 1
            print(f"NOT SAID:\n{b.text}")
        else:
            now = now[at + 1 :]  # The replies are printed in their order.
    print(f"{seen} replies, {bad} not as printed")
    if bad:
        sys.exit(1)


def desk(ada: int, ben_mon: int, ben_tue: int) -> set[int]:
    """Ada's possible hours in all."""
    return {a + b for a, b, c, d in product(range(ada + 1), range(ada + 1), range(ben_mon + 1), range(ben_tue + 1)) if a + c >= 5 and b + d >= 4}


def tickets(seats: int, coins: int) -> set[int]:
    return {a + c for a, c in product(range(seats + 1), repeat=2) if a + c <= seats and 5 * a + 3 * c >= coins and c >= 4}


def choice(ada: int, ben: int, tight: bool) -> set[int]:
    """Ada's hours on Monday. Without the brackets nothing limits the right alternative, so numbers up to 9 are tried."""
    left = {a for a, b in product(range(ada + 1), range(ben + 1)) if a + b >= 5 and a >= 2}
    right = {a for a, b in product(range(ada + 1), range(ben + 1)) if a + b >= 5 and b >= 4} if tight else {a for a, b in product(range(10), repeat=2) if b >= 4}
    return left | right


def facts() -> Iterator[tuple[str, bool]]:
    yield "a plan with 3 hours for Ada", 3 in desk(4, 4, 2)
    yield "no plan without Ben on Monday", not desk(4, 0, 2)
    yield "7 hours for Ada, and not 9", 7 in desk(4, 4, 2) and 9 not in desk(4, 4, 2)
    yield "a wrong plan with 0 hours without the brackets", 0 in choice(4, 0, False)
    yield "none with them", not choice(4, 0, True)
    yield "10 tickets for 40 coins", 10 in tickets(10, 40)
    yield "none for 43", not tickets(10, 43)
    yield "9 tickets for 35, and not 8", 9 in tickets(10, 35) and 8 not in tickets(10, 35)


def patch() -> None:
    path = "doc/TUTORIAL.md"
    old = (ROOT / path).read_text()
    assert old.count(NEXT) == 1 and "## 4. " in old and "## 5. " not in old
    _, _, section = parts()
    section = re.sub(r"^## ", "### ", section, flags=re.M).replace("](ANSWERS.md)", "](../scripts/lu6/ANSWERS.md)")
    new = old.replace(NEXT, "## 5. Several unknowns at once\n\n" + section.strip() + "\n\n" + NEXT)
    sys.stdout.writelines(difflib.unified_diff(old.splitlines(True), new.splitlines(True), f"a/{path}", f"b/{path}"))


if __name__ == "__main__":
    match sys.argv[1:]:
        case ["replies"]:
            replies()
        case ["plans"]:
            every = list(facts())
            print("\n".join(f"{'right' if ok else 'WRONG'}: {what}" for what, ok in every))
            sys.exit(not all(ok for _, ok in every))
        case ["patch"]:
            patch()
        case _:
            sys.exit(__doc__)
