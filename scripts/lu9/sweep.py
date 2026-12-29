#!/usr/bin/env python3
"""Step LU9: the query of `CHOICE.md` at many inputs, each reply against all ways to spend the grant.

    sweep.py > FILE    # asks Lean, writes one line for each request, and fails if a reply is wrong

It needs the build that the page has. The query is taken from the page, and the ways from `covers` in `scripts/lu8/session.py`."""

from __future__ import annotations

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
sys.path.insert(0, str(ROOT / "scripts/lu8"))

from session import Cover, covers  # noqa: E402

Kind = Literal["plan", "none", "plan from the table", "none from the table", "open"]
MARK = "@@ "
HOURS = (0, 20, 60, 150)
GRANTS = (*range(0, 1300, 65), 390, 475, 480, 500, 501, 510, 750, 1000, 1005, *range(2150, 2351, 25), *range(3285, 3486, 25), 4110)


def query() -> str:
    """The first file of the page, up to its first question."""
    found = re.search(r"<<'LEAN'\n(.*?)^#logic_neg_find", (HERE / "CHOICE.md").read_text(), re.M | re.S)
    assert found, "the page has no query"
    return found[1]


def kind(said: str) -> Kind:
    table = "query's table" in said
    if "has a result: " in said:
        return "plan from the table" if table else "plan"
    if "no result at this input" in said:
        return "none from the table" if table else "none"
    assert "undecided" in said or "unanswered" in said, said
    return "open"


def right(said: str, hours: int, grant: int) -> bool:
    """A plan has to be one of the ways, with its number. A no needs that there is none."""
    ways = covers(hours, grant)
    plan = re.search(r"has a result: (\d+),.* with ada = (\d+), ben = (\d+) and agency = (\d+)", said)
    match kind(said):
        case "plan" | "plan from the table":
            assert plan, said
            n, a, b, c = (int(x) for x in plan.groups())
            return Cover(a, b, c) in ways and n == a + b + c
        case "none" | "none from the table":
            return not ways
        case "open":
            return True


def main() -> int:
    asked = [(h, g) for h in HOURS for g in sorted(set(GRANTS))]
    text = query() + "".join(
        f'#eval IO.println "{MARK}{h} {g}"\n#logic_neg_find desk.replyAny (Request.any (desk.input (hours := {h}) (grant := {g}))) run\n' for h, g in asked
    )
    with tempfile.TemporaryDirectory() as d:
        file = Path(d) / "Sweep.lean"
        file.write_text(text)
        out = subprocess.run(["lake", "env", "lean", str(file)], cwd=ROOT, stdout=subprocess.PIPE, text=True, check=False).stdout
    said = [part.split("\n", 1) for part in out.split(MARK)[1:]]
    assert [s[0] for s in said] == [f"{h} {g}" for h, g in asked], "a request without a reply"
    kinds: Counter[Kind] = Counter()
    wrong = 0
    for (h, g), (_, reply) in zip(asked, said):
        k, ok = kind(reply), right(reply, h, g)
        kinds[k] += 1
        wrong += not ok
        print(f"{h:4} hours {g:5} euros  {'ok   ' if ok else 'WRONG'}  {k}; ways: {len(covers(h, g))}")
    print(f"{len(asked)} requests, {wrong} wrong: " + ", ".join(f"{n} {k}" for k, n in sorted(kinds.items())))
    return int(wrong > 0)


if __name__ == "__main__":
    sys.exit(main())
