#!/usr/bin/env python3
"""Step M180A: replies of `#logic_neg_find (changing := x)` to queries with choices, compared with step M180's record.

    python3 scripts/m180a/check.py DIR    # asks the command, four processes at once, and prints the counts

It asks every request of `scripts/m180/runs.jsonl` about a query with a choice: once without a name, and once for each input. The expected line is written here from recorded numbers: step M189's for the finder `retry`, which is the command's since step
M189A, and also since step M199A for these requests. That step judged them without Lean. The rest of the reply has to be the one without a name. Where there is a result no change is needed. First `lake build Cleap.Bridge.M180Client Cleap.Bridge.M171Client` in the project.
"""

from __future__ import annotations

import importlib.util
import json
import lzma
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
M180 = HERE.parent / "m180"
JOBS = os.cpu_count() or 1
HEAD = "import Cleap.Bridge.M180Client\nimport Cleap.Bridge.M171Client\nopen Cleap.Std Cleap.Bridge.NegTable\n"
CHECKED = "found by a search over whole numbers, not with the table, and checked by the kernel on the query itself"
FROM_TABLE = "how it has to change is only said where the fast search answers"


class Case(NamedTuple):
    group: str
    key: str
    lean: str
    declared: str
    kind: str
    """What the record says of the request: `no`, `yes` or `table`."""
    lines: tuple[tuple[str, str], ...]
    """A name, and a pattern for its line."""


def load() -> Any:
    """Step M180's program, for its requests."""
    spec = importlib.util.spec_from_file_location("m180_run", M180 / "run.py")
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules["m180_run"] = module
    spec.loader.exec_module(module)
    return module


def direction(d: dict[str, Any], today: int, word: str, k: int) -> str | None:
    """A pattern for one direction, or nothing where no number helps. The reason why an alternative is open isn't in the record."""
    def by(n: int) -> str:
        return f"{abs(n - today)} {word}"

    def opened() -> str:
        return " and ".join(rf"alternative {w + 1} of {k} is open \([^()]*\)" for w in d["open_"])

    match d["kind"]:
        case "never":
            return None
        case "exactly":
            return re.escape(f"exactly {by(d['n'])} is enough ({d['n']}), by alternative {d['way'] + 1} of {k}")
        case "enough":
            least = "" if d["least"] is None else re.escape(f"at least {by(d['least'])} is needed ({d['least']}), and ")
            return re.escape(f"{by(d['n'])} is enough ({d['n']}), by alternative {d['way'] + 1} of {k}; ") + least + "whether a smaller change is enough is undecided, since " + opened()
        case "atLeast":
            return re.escape(f"at least {by(d['least'])} is needed ({d['least']}), and whether that is enough is undecided, since ") + opened()
        case "undecided":
            return f"whether {word} helps is undecided, since {opened()}"
    raise ValueError(d["kind"])


def retried() -> dict[tuple[str, int], dict[str, Any]]:
    """What step M189 recorded for the finder that the command has since step M189A: by request and input, as Lean counts it."""
    text = lzma.decompress((HERE.parent / "m189" / "data" / "lines.jsonl.xz").read_bytes()).decode()
    return {(r["key"], r["input"]): r for r in map(json.loads, text.splitlines()) if r["side"] == "retry"}


def cases() -> list[Case]:
    every = load().asks()
    now = retried()
    out: list[Case] = []
    for r in map(json.loads, (M180 / "runs.jsonl").read_text().splitlines()):
        a = every[r["index"]]
        assert (a.group, a.key) == (r["group"], r["key"])
        if a.count == 1:
            continue
        lines: list[tuple[str, str]] = []
        mine = [now[a.key, k] for k in range(len(a.names))]
        # Step M180 recorded "table" for six that the plain reply answers since step M182A.
        kind: str = mine[0]["said"]
        if kind == "no":
            for i in mine:
                # Lean counts the inputs from the last one.
                place = len(a.names) - 1 - i["input"]
                said = [x for x in (direction(i["up"], a.today[place], "more", a.count), direction(i["less"], a.today[place], "less", a.count)) if x is not None]
                lines.append((a.names[place], "; ".join(said) or "no number helps while the other inputs stay as they are"))
        else:
            lines = [(x, "no change is needed" if kind == "yes" else FROM_TABLE) for x in a.names]
        out.append(Case(a.group, a.key, a.lean, a.declared, kind, tuple(lines)))
    return out


def part(out: Path, k: int, mine: list[Case]) -> list[str]:
    """The replies of one process, in the order of the commands."""
    text = HEAD
    for c in mine:
        text += c.declared + "".join(f'#print "M180A"\n#logic_neg_find {named}{c.lean}\n' for named in ("", *(f"(changing := {x}) " for x, _ in c.lines)))
    path = out / f"ask{k}.lean"
    path.write_text(text + '#print "M180A"\n')
    r = subprocess.run(["lake", "env", "lean", "-Dbackward.match.sparseCases=false", str(path)], cwd=ROOT, capture_output=True, text=True, check=False)
    if r.returncode:
        sys.exit(r.stdout[-3000:] + r.stderr[-1000:])
    # What a declaration prints comes after the reply before it. A reply of the table has no last line of its own.
    return [m.group(0) if (m := re.match(rf"(?s).*?{re.escape(CHECKED)}", x)) else x.strip() for x in r.stdout.split("M180A\n")[1:-1]]


def right(c: Case, plain: str, name: str, pattern: str, got: str) -> bool:
    if c.kind == "table":
        return got == f"{plain}\n{name}: {FROM_TABLE}"
    before, after = plain.removesuffix(CHECKED), f"\n{CHECKED}"
    return plain.endswith(CHECKED) and got.startswith(before) and got.endswith(after) and re.fullmatch(f"{re.escape(name)}: {pattern}", got[len(before): -len(after)]) is not None


def main(args: list[str]) -> None:
    if len(args) != 1:
        sys.exit(__doc__)
    out = Path(args[0]).resolve()
    out.mkdir(parents=True, exist_ok=True)
    # A query's requests stay together, since the first of them declares it.
    blocks: list[list[Case]] = []
    for c in cases():
        if c.declared or not blocks or c.group not in ("random", "steps"):
            blocks.append([])
        blocks[-1].append(c)
    parts = [[c for b in blocks[k::JOBS] for c in b] for k in range(JOBS)]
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
            for name, pattern in c.lines:
                kinds[c.group, "table" if c.kind == "table" else "no change" if c.kind == "yes" else "open" if "undecided" in pattern else "exact" if "exactly" in pattern else "none helps"] += 1
                got = next(left)
                if not right(c, plain, name, pattern, got):
                    wrong.append(f"{c.group}, {c.key}: not {name}: {pattern}, but\n{got}")
        assert next(left, None) is None
    columns = ("exact", "open", "none helps", "no change", "table")
    print(f"{'group':8s} {'requests':>8s} " + " ".join(f"{x:>10s}" for x in columns))
    for g in sorted(asked):
        print(f"{g:8s} {asked[g]:8d} " + " ".join(f"{kinds[g, x]:10d}" for x in columns))
    print(f"{'all':8s} {sum(asked.values()):8d} " + " ".join(f"{sum(n for (_, k), n in kinds.items() if k == x):10d}" for x in columns))
    print(f"wrong: {len(wrong)}" + "".join(f"\n  {x}" for x in wrong[:20]))
    if wrong:
        sys.exit(1)


if __name__ == "__main__":
    main(sys.argv[1:])
