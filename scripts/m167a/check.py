#!/usr/bin/env python3
"""Step M167A: replies of `#logic_neg_find (changing := x)`, compared with step M167's record.

    python3 scripts/m167a/check.py DIR    # asks the command, four processes at once, and prints the counts

For each request with a "no" in `scripts/m167/runs.jsonl` it names two inputs: one that has an exact number there, if any has one, and one that can't help. The expected line is written here from the record's numbers, which step M167 compared
with a count of plans without Lean. Each request is also asked without a name, and that reply has to be the same but for the one line. Step M167's requests with a result are asked too: no change is needed there.
First `lake build` in the project.
"""

from __future__ import annotations

import importlib.util
import json
import os
import re
import subprocess
import sys
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Any, NamedTuple

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
M167 = HERE.parent / "m167"
JOBS = os.cpu_count() or 1
HEAD = "import Cleap.Bridge.NegFind\nimport Cleap.Bridge.LU1Client\nimport Cleap.Bridge.LU3Client\nimport Cleap.Bridge.M148Client\n"
CHECKED = "found by a search over whole numbers, not with the table, and checked by the kernel on the query itself"


class Case(NamedTuple):
    group: str
    key: str
    lean: str
    declared: str
    lines: tuple[tuple[str, str], ...]
    """A name, and the line that is expected for it."""


def load() -> Any:
    """Step M167's program, for its requests."""
    spec = importlib.util.spec_from_file_location("m167_run", M167 / "run.py")
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules["m167_run"] = module
    spec.loader.exec_module(module)
    return module


def expected(name: str, today: int, ends: dict[bool, dict[str, Any]]) -> str:
    """The line for one input, from what is recorded upwards (`True`) and downwards."""
    said = [f"exactly {abs(ends[up]['number'] - today)} {word} is enough ({ends[up]['number']})" for up, word in ((True, "more"), (False, "less")) if ends[up]["how"] == "exactly"]
    assert all(e["how"] in ("exactly", "never") for e in ends.values())
    return f"{name}: {'; '.join(said) or 'no number helps while the other inputs stay as they are'}"


def cases() -> list[Case]:
    run = load()
    every = run.asks()
    out: list[Case] = []
    for r in map(json.loads, (M167 / "runs.jsonl").read_text().splitlines()):
        a = every[r["index"]]
        assert (a.group, a.key) == (r["group"], r["key"])
        ends: dict[int, dict[bool, dict[str, Any]]] = {}
        for e in r["endings"]:
            ends.setdefault(e["input"], {})[e["up"]] = e
        helps = [i for i, e in ends.items() if any(x["how"] == "exactly" for x in e.values())]
        no_use = [i for i in ends if i not in helps]
        # Not always the same input: the place of the request in the record decides.
        chosen = [xs[r["index"] % len(xs)] for xs in (helps, no_use) if xs]
        lines = tuple((a.names[i], expected(a.names[i], a.today[i], ends[i])) for i in chosen) if r["said"] == "no" else ((a.names[0], f"{a.names[0]}: no change is needed"),)
        out.append(Case(a.group, a.key, a.lean, a.declared, lines))
    return out


def part(out: Path, k: int, mine: list[Case]) -> list[str]:
    """The replies of one process, in the order of the commands."""
    text = HEAD + "open Cleap.Std (N)\nopen Cleap.Bridge.NegTable Cleap.Bridge.LU1Client Cleap.Bridge.LU3Client Cleap.Bridge.M148Client\n"
    for c in mine:
        text += c.declared + "".join(f'#print "M167A"\n#logic_neg_find {named}{c.lean}\n' for named in ("", *(f"(changing := {x}) " for x, _ in c.lines)))
    path = out / f"ask{k}.lean"
    path.write_text(text + '#print "M167A"\n')
    r = subprocess.run(["lake", "env", "lean", "-Dbackward.match.sparseCases=false", str(path)], cwd=ROOT, capture_output=True, text=True, check=False)
    if r.returncode:
        sys.exit(r.stdout[-3000:] + r.stderr[-1000:])
    # What a declaration prints comes after the reply before it, and doesn't begin with a word of the command.
    return [m.group(0) if (m := re.match(rf"(?s).*?{re.escape(CHECKED)}", x.strip())) else x.strip()[:300] for x in r.stdout.split("M167A\n")[1:-1]]


def main(args: list[str]) -> None:
    if len(args) != 1:
        sys.exit(__doc__)
    out = Path(args[0]).resolve()
    out.mkdir(parents=True, exist_ok=True)
    every = cases()
    parts = [every[k::JOBS] for k in range(JOBS)]
    with ThreadPoolExecutor(JOBS) as pool:
        said = list(pool.map(lambda k: part(out, k, parts[k]), range(JOBS)))
    asked: Counter[str] = Counter()
    kinds: Counter[tuple[str, str]] = Counter()
    wrong: list[str] = []
    for mine, replies in zip(parts, said, strict=True):
        left = iter(replies)
        for c in mine:
            asked[c.group] += 1
            plain = next(left)
            if not plain.endswith(CHECKED):
                wrong.append(f"{c.group}, {c.key}: {plain}")
            for _, line in c.lines:
                kinds[c.group, "exact" if "enough" in line else "no change" if "change" in line else "none helps"] += 1
                if next(left) != f"{plain.removesuffix(CHECKED)}{line}\n{CHECKED}":
                    wrong.append(f"{c.group}, {c.key}: not {line}")
        assert next(left, None) is None
    print(f"{'group':10s} {'requests':>8s} {'exact':>6s} {'none helps':>10s} {'no change':>9s}")
    for g, n in asked.items():
        print(f"{g:10s} {n:8d} {kinds[g, 'exact']:6d} {kinds[g, 'none helps']:10d} {kinds[g, 'no change']:9d}")
    print(f"{'all':10s} {sum(asked.values()):8d} " + " ".join(f"{sum(n for (_, k), n in kinds.items() if k == kind):{w}d}" for kind, w in (("exact", 6), ("none helps", 10), ("no change", 9))))
    print(f"wrong: {len(wrong)}" + "".join(f"\n  {x}" for x in wrong))
    if wrong:
        sys.exit(1)


if __name__ == "__main__":
    main(sys.argv[1:])
