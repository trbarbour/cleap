#!/usr/bin/env python3
"""Step LU7: the second desk session `TRY.md` and the answers of its exercise, checked and turned into a patch.

    check.py replies          # runs every block in the printed order, in a scratch directory, and compares each printed reply
    check.py plans            # the same questions without Lean, by trying all plans
    check.py patch > FILE     # the change to doc/TUTORIAL.md: the sections of TRY.md after the set-up, before "Where to go next"

`replies` needs `lake build Cleap.Bridge.NegFind Cleap.Bridge.GraphGenPair Cleap.Bridge.NegTableGen` first, which the set-up has.
`patch` takes the next free section number, so it works before and after the patch of step LU6."""

from __future__ import annotations

import difflib
import re
import subprocess
import sys
from collections.abc import Iterator
from itertools import product
from pathlib import Path
from typing import Literal, NamedTuple

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
SETUP, SECTION = "<!-- set-up -->\n", "<!-- section -->\n"
NEXT = "## Where to go next\n"
TITLE = "Totals, one changed rule, and a choice"
MARK = "=== end of block ==="


class Block(NamedTuple):
    kind: Literal["sh", "text"]
    text: str


class Turn(NamedTuple):
    """A shell block and the replies that the reader should see after it, in their order."""

    shell: str
    replies: tuple[str, ...]


def blocks(text: str) -> Iterator[Block]:
    found = re.findall(r"^```(\w+)\n(.*?)^```$", text, re.M | re.S)
    assert text.count("\n```") == 2 * len(found), "a block without a kind"
    for kind, body in found:
        assert kind in ("sh", "text"), kind
        yield Block("sh" if kind == "sh" else "text", body)


def turns(every: Iterator[Block]) -> list[Turn]:
    done: list[Turn] = []
    for b in every:
        if b.kind == "sh":
            done.append(Turn(b.text, ()))
        else:
            assert done, "a reply before any command"
            done[-1] = Turn(done[-1].shell, (*done[-1].replies, b.text.rstrip("\n")))
    return done


def parts() -> tuple[str, str]:
    """The set-up and the sections."""
    _, rest = (HERE / "TRY.md").read_text().split(SETUP)
    setup, section = rest.split(SECTION)
    return setup, section


def missing(said: str, wanted: tuple[str, ...]) -> list[str]:
    """The replies that weren't said, or not in this order."""
    lost: list[str] = []
    at = 0
    for reply in wanted:
        found = said.find(reply, at)
        if found < 0:
            lost.append(reply)
        else:
            at = found + len(reply)
    return lost


def replies() -> None:
    """One shell for all blocks, as a reader has it. The clone and the first build are left out."""
    setup, section = parts()
    scratch = turns(blocks(setup))[1:]
    assert len(scratch) == 1 and "mktemp" in scratch[0].shell
    every = [*scratch, *turns(blocks(section)), *turns(blocks((HERE / "ANSWERS.md").read_text()))]
    script = "set -euo pipefail\ntrap 'rm -r \"$work\"' EXIT\n" + "".join(f"{t.shell}echo '{MARK}'\n" for t in every)
    run = subprocess.run(["bash", "-c", script], cwd=ROOT, capture_output=True, text=True, check=False)
    if run.returncode:
        sys.exit(f"a block failed:\n{run.stdout[-3000:]}\n{run.stderr[-3000:]}")
    said = run.stdout.split(MARK + "\n")
    assert len(said) == len(every) + 1 and not said[-1], "each block ends with its mark"
    lost = [r for t, s in zip(every, said) for r in missing(s, t.replies)]
    for reply in lost:
        print(f"NOT SAID:\n{reply}\n")
    print(f"{sum(len(t.replies) for t in every)} replies, {len(lost)} not as printed")
    if lost:
        sys.exit(1)


class Plan(NamedTuple):
    a_mon: int
    a_tue: int
    b_mon: int
    b_tue: int


HOURS = [Plan(*p) for p in product(range(10), repeat=4)]
"""All plans up to 9 hours a day for each person, which is more than any cap below."""


def totals(need_mon: int) -> set[int]:
    """The hours in all that some plan has."""
    return {sum(p) for p in HOURS if p.a_mon <= 4 and p.a_tue <= 4 and p.b_mon <= 4 and p.b_tue <= 2 and p.a_mon + p.b_mon >= need_mon and p.a_tue + p.b_tue >= 4}


def one_day(ada: int, ben: int, tight: bool) -> set[Plan]:
    """The plans where Ben comes on one day only. Without the brackets the caps and needs count for the left alternative alone."""

    def desk(p: Plan) -> bool:
        return max(p.a_mon, p.a_tue) <= ada and max(p.b_mon, p.b_tue) <= ben and p.a_mon + p.b_mon >= 5 and p.a_tue + p.b_tue >= 4

    return {p for p in HOURS if (desk(p) and p.b_mon == 0) or ((desk(p) or not tight) and p.b_tue == 0)}


def baker(oven: int, wish: bool = False) -> set[tuple[int, int, int]]:
    """Loaves, rolls and cakes. Each takes a place at least, so no number is above the oven's."""
    return {
        (loaves, rolls, cakes)
        for loaves, rolls, cakes in product(range(2, oven + 1), range(6, oven + 1), range(1, oven + 1))
        if 4 * loaves + rolls + 2 * cakes <= oven and (not wish or loaves >= 4 or cakes >= 3)
    }


def facts() -> Iterator[tuple[str, bool]]:
    things = {sum(p) for p in baker(24)}
    yield "Monday needs 5: 9 hours in all", 9 in totals(5)
    yield "Monday needs 6: 10 hours, and not 9", 10 in totals(6) and 9 not in totals(6)
    yield "Monday needs 9: no plan, and one with 8", not totals(9) and bool(totals(8))
    yield "Ben on one day, without the brackets: nobody works", Plan(0, 0, 0, 0) in one_day(3, 4, False)
    yield "with them: no plan", not one_day(3, 4, True)
    yield "with 4 hours for Ada: 4, 4, 1 and 0", Plan(4, 4, 1, 0) in one_day(4, 4, True)
    yield "Ada's hours in all: 5, and not 4", min(p.a_mon + p.a_tue for p in one_day(4, 4, True)) == 5
    yield "17 things from 24 places, and not 18", 17 in things and 18 not in things
    yield "none from 15, and some from 16", not baker(15) and bool(baker(16))
    yield "none from 19 with the wish", not baker(19, True)
    yield "2 loaves, 6 rolls and 3 cakes from 20", (2, 6, 3) in baker(20, True)


def patch() -> None:
    path = "doc/TUTORIAL.md"
    old = (ROOT / path).read_text()
    assert old.count(NEXT) == 1 and TITLE not in old
    number = 1 + max(int(n) for n in re.findall(r"^## (\d+)\. ", old, re.M))
    _, section = parts()
    section = re.sub(r"^## ", "### ", section, flags=re.M).replace("](ANSWERS.md)", "](../scripts/lu7/ANSWERS.md)")
    new = old.replace(NEXT, f"## {number}. {TITLE}\n\n{section.strip()}\n\n{NEXT}")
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
