#!/usr/bin/env python3
"""Step M211: the recorded requests of the steps before, with `#m211_find`. PROTOCOL.md, 4.

    python3 scripts/m211/older.py lines DIR     # step M198A's 2,089 lines, with `scripts/m198a/check.py`; about five minutes with four processes
    python3 scripts/m211/older.py plain DIR     # steps M170's, M174's and M143A's 1,818 plain requests, in a copy of `scripts/m202a` that is made and removed; three processes

`lines` counts the replies that differ from the record by what the record says: a line about a change may be new where the command said nothing, and no other reply may differ."""

from __future__ import annotations

import importlib.util
import json
import shutil
import subprocess
import sys
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
SCRIPTS = HERE.parent
COPY = SCRIPTS / "m211_copy"


def load(name: str, path: Path) -> Any:
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec and spec.loader
    module: Any = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


def lines(out: Path) -> None:
    check = load("m198a_check", SCRIPTS / "m198a" / "check.py")
    # A macro is tried before the command, so the same files ask the other command.
    head, rest = check.HEAD.split("open ", 1)
    check.HEAD = f"{head}import Cleap.Bridge.M211Repair\nopen {rest}macro_rules | `(#logic_neg_find (changing := $x) $e) => `(#m211_find (changing := $x) $e)\n"
    want = check.expected()
    parts = check.M198.chunks(check.M198.requests(), check.SIZE)
    with ThreadPoolExecutor(check.JOBS) as pool:
        said = list(pool.map(lambda k: check.part(out, k, parts[k]), range(len(parts))))
    counts: Counter[str] = Counter()
    for k, mine in enumerate(parts):
        asked = [(r, x) for r in mine for x in r.names]
        assert len(said[k]) == len(asked), k
        for (r, x), got in zip(asked, said[k], strict=True):
            was = want.pop((r.key, x))[1]
            silent = "is only said where the fast search answers" in was or "isn't read for this query" in was
            counts["the same" if got == was else "new, where nothing was said" if silent else "DIFFERENT"] += 1
            if got != was and not silent:
                print(f"{r.key}, {x}\n  recorded: {was}\n  now:      {got}")
    assert not want
    print("## Step M198A's lines\n\n" + "\n".join(f"{k}: {n}" for k, n in sorted(counts.items())))


def plain(out: Path) -> None:
    assert not COPY.exists(), COPY
    shutil.copytree(SCRIPTS / "m202a", COPY, ignore=shutil.ignore_patterns(".lake", "data", "__pycache__"))
    try:
        path = COPY / "Before.lean"
        text = path.read_text().replace("import Cleap.Bridge.NegFind\n", "import Cleap.Bridge.M211Repair\n")
        for a, b in (("(← `(command| #logic_neg_find $e))", "(← `(command| #m211_find $e))"), ("(← `(command| #m202a_before $e))", "(← `(command| #logic_neg_find $e))")):
            assert text.count(a) == 1, a
            text = text.replace(a, b)
        path.write_text(text)
        path = COPY / "measure.py"
        text = path.read_text()
        old = '{"before": "#m202a_before", "now": "#logic_neg_find", "before again": "#m202a_before"}'
        assert text.count(old) == 1
        path.write_text(text.replace(old, '{"before": "#logic_neg_find", "now": "#m211_find", "before again": "#logic_neg_find"}'))
        subprocess.run(["lake", "build"], cwd=COPY, check=True, capture_output=True)
        for what in ("asked", "sweep"):
            subprocess.run([sys.executable, "measure.py", what, str(out)], cwd=COPY, check=True)
    finally:
        shutil.rmtree(COPY)
    print("## The plain requests of steps M170, M174 and M143A\n")
    for what in ("asked", "sweep"):
        by: dict[str, dict[str, Any]] = defaultdict(dict)
        for r in map(json.loads, (out / f"{what}.jsonl").read_text().splitlines()):
            by[r["key"]][r["side"]] = r.get("text", r.get("said"))
        other = [k for k, v in by.items() if v["before"] != v["now"]]
        print(f"{what}: {len(by)} requests, {len(other)} with another text")
        for k in other:
            print(f"  {k}\n    before: {by[k]['before']}\n    now:    {by[k]['now']}")


def main(args: list[str]) -> None:
    match args:
        case [("lines" | "plain") as what, directory]:
            out = Path(directory).resolve()
            out.mkdir(parents=True, exist_ok=True)
            {"lines": lines, "plain": plain}[what](out)
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
