#!/usr/bin/env python3
"""Step M188A: replies of `#logic_neg_find (changing := x)` to requests for one value, compared with step M188's record.

    python3 scripts/m188a/check.py DIR    # asks the command, four processes at once, and prints the counts

It asks every request of `scripts/m188/runs.jsonl`: once without a name, and once for each input. The expected line is written here from the record's numbers, which step M188 compared with a count of every case without Lean. Five directions were open
in the record. The second search closes them (step M189A), so there the count itself is what is expected. The rest of the reply
has to be the one without a name. First `lake build Cleap.Bridge.M188Client Cleap.Bridge.M171Client Cleap.Bridge.NegFind` in the project.
"""

from __future__ import annotations

import importlib.util
import json
import re
import sys
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Any, NamedTuple

SCRIPTS = Path(__file__).resolve().parent.parent


def load(step: str, file: str) -> Any:
    spec = importlib.util.spec_from_file_location(f"{step}_{file}", SCRIPTS / step / f"{file}.py")
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[f"{step}_{file}"] = module
    spec.loader.exec_module(module)
    return module


M180A = load("m180a", "check")
M188 = load("m188", "run")
M180A.HEAD = "import Cleap.Bridge.M188Client\nimport Cleap.Bridge.M171Client\nimport Cleap.Bridge.NegFind\nopen Cleap.Std Cleap.Bridge.NegTable\n"
M180A.JOBS = M188.JOBS
NOTHING = "no number helps while the other inputs stay as they are"


class Expected(NamedTuple):
    group: str
    kind: str
    lines: tuple[tuple[str, str, str], ...]
    """An input, what stands before the colon in its line, and a pattern for the rest."""


def closed(a: Any, place: int, up: bool, d: dict[str, Any]) -> dict[str, Any]:
    """The record of one direction. Where it was open, the nearest number by counting, and the first alternative that has it."""
    if d["kind"] in ("exactly", "never"):
        return d
    today = a.today[place]
    for n in range(today + 1, M188.FAR + 1) if up else range(today - 1, -1, -1):
        if ways := a.ways((*a.today[:place], n, *a.today[place + 1 :])):
            return {"kind": "exactly", "n": n, "way": min(ways)}
    return {"kind": "never"}


def cases() -> list[tuple[Any, Expected]]:
    """Each request for step M180A's program, and what is expected of it."""
    every = M188.asks()
    out: list[tuple[Any, Expected]] = []
    for r in map(json.loads, (SCRIPTS / "m188" / "runs.jsonl").read_text().splitlines()):
        a = every[r["index"]]
        assert a.key == r["key"]
        lines: list[tuple[str, str, str]] = []
        if r["said"] == "no":
            assert len(r["inputs"]) == len(a.inputs)
            for i in r["inputs"]:
                # Lean counts the inputs from the last one.
                place = len(a.inputs) - 1 - i["input"]
                said = [x for word, d in (("more", i["up"]), ("less", i["less"])) if (x := M180A.direction(closed(a, place, word == "more", d), a.today[place], word, a.count)) is not None]
                # Where there is no choice, no alternative is named.
                rest = ("; ".join(said) or NOTHING).replace(re.escape(", by alternative 1 of 1"), "") if a.count == 1 else "; ".join(said) or NOTHING
                lines.append((a.inputs[place], f"{a.inputs[place]}, for the result {a.value}", rest))
        else:
            lines = [(x, x, "no change is needed" if r["said"] == "yes" else M180A.FROM_TABLE) for x in a.inputs]
        case = M180A.Case(a.group, a.key, a.lean(a.today), a.declared, r["said"], tuple((x, p) for x, _, p in lines))
        out.append((case, Expected(a.group, r["said"], tuple(lines))))
    return out


def main(args: list[str]) -> None:
    if len(args) != 1:
        sys.exit(__doc__)
    out = Path(args[0]).resolve()
    out.mkdir(parents=True, exist_ok=True)
    # A generated query's requests stay together, since the first of them declares it.
    blocks: list[list[tuple[Any, Expected]]] = []
    for c in cases():
        if c[0].declared or not blocks or c[0].group not in ("random", "steps"):
            blocks.append([])
        blocks[-1].append(c)
    jobs = M180A.JOBS
    parts = [[c for b in blocks[k::jobs] for c in b] for k in range(jobs)]
    with ThreadPoolExecutor(jobs) as pool:
        said = list(pool.map(lambda k: M180A.part(out, k, [c for c, _ in parts[k]]), range(jobs)))
    asked: Counter[str] = Counter()
    kinds: Counter[tuple[str, str]] = Counter()
    wrong: list[str] = []
    noticed = made = 0
    for mine, replies in zip(parts, said, strict=True):
        left = iter(replies)
        for c, e in mine:
            asked[e.group] += 1
            plain = next(left)
            for _, name, pattern in e.lines:
                kinds[e.group, "table" if e.kind == "table" else "no change" if e.kind == "yes" else "open" if "undecided" in pattern else "exact" if "exactly" in pattern else "none helps"] += 1
                got = next(left)
                if not M180A.right(c, plain, name, pattern, got):
                    wrong.append(f"{c.key}: not {name}: {pattern}, but\n{got}")
                elif e.kind == "no":
                    # A control: the same reply for another requested number has to be refused.
                    made += 1
                    noticed += not M180A.right(c, plain, name, pattern, got.replace(", for the result ", ", for the result 1"))
        assert next(left, None) is None
    columns = ("exact", "open", "none helps", "no change", "table")
    print(f"{'group':8s} {'requests':>8s} " + " ".join(f"{x:>10s}" for x in columns))
    for g in asked:
        print(f"{g:8s} {asked[g]:8d} " + " ".join(f"{kinds[g, x]:10d}" for x in columns))
    print(f"{'all':8s} {sum(asked.values()):8d} " + " ".join(f"{sum(n for (_, k), n in kinds.items() if k == x):10d}" for x in columns))
    print(f"another requested number in the line: {made}, noticed: {noticed}")
    print(f"wrong: {len(wrong)}" + "".join(f"\n  {x}" for x in wrong[:20]))
    if wrong or noticed != made:
        sys.exit(1)


if __name__ == "__main__":
    main(sys.argv[1:])
