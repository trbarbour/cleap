#!/usr/bin/env python3
"""Step M198A: replies of `#logic_neg_find (changing := x)`, letter for letter against step M198's record.

    python3 scripts/m198a/check.py DIR    # asks the command, JOBS processes (four unless it is set), and prints the counts

It asks every request of `scripts/m198/measure.py` with the command's own limits, once for each input. The expected reply is `ours` of the record, which step M198 compared with a full count and with separate counters. Where today's input has a result there is only the plain line, `command`.
A reply that differs is printed whole, and the run fails. First `lake build Cleap.Bridge.NegFind` and the clients that `scripts/m198/Trial.lean` imports, in the project.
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
from typing import Any

SCRIPTS = Path(__file__).resolve().parent.parent
ROOT = SCRIPTS.parent
JOBS = int(os.environ.get("JOBS", "4"))
SIZE = 12
"""Requests in one file. Those of one query stay together."""
MARK = "M198A\n"


def study() -> Any:
    path = SCRIPTS / "m198" / "measure.py"
    spec = importlib.util.spec_from_file_location("m198_measure", path)
    assert spec and spec.loader
    module: Any = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


M198 = study()
HEAD = M198.HEAD.replace("import Trial\n", "".join(sorted({f"{x}\n" for x in re.findall(r"(?m)^import Cleap\.\S+", (SCRIPTS / "m198" / "Trial.lean").read_text())} | {"import Cleap.Bridge.NegFind\n"})))


def expected() -> dict[tuple[str, str], tuple[str, str]]:
    """What stands for each request and input: whether it has a result, and the whole reply."""
    return {(r["key"], r["name"]): (r["said"], r.get("ours", r["command"])) for r in M198.records(SCRIPTS / "m198" / "data", "asked") if r["setting"] == "command"}


def part(out: Path, k: int, mine: list[Any]) -> list[str]:
    text, seen = HEAD, set[str]()
    for r in mine:
        text += "" if r.declared in seen else r.declared
        seen.add(r.declared)
        text += "".join(f'#eval IO.print "{MARK[:-1]}\\n"\n#logic_neg_find (changing := {x}) {r.lean}\n' for x in r.names)
        text += '#eval IO.print "M198A end\\n"\n'
    path = out / f"ask{k:03}.lean"
    path.write_text(text)
    ran = subprocess.run(["lake", "env", "lean", "-Dbackward.match.sparseCases=false", str(path)], cwd=ROOT, capture_output=True, text=True, check=False)
    if ran.returncode:
        sys.exit(f"{path}: {(ran.stdout + ran.stderr)[-3000:]}")
    # What a declaration prints comes after the mark that ends the replies before it.
    return [y.strip() for x in ran.stdout.split("M198A end\n") for y in x.split(MARK)[1:]]


def main(args: list[str]) -> None:
    if len(args) != 1:
        sys.exit(__doc__)
    out = Path(args[0]).resolve()
    out.mkdir(parents=True, exist_ok=True)
    want = expected()
    parts = M198.chunks(M198.requests(), SIZE)
    order = sorted(range(len(parts)), key=lambda k: parts[k][0].settings == M198.SMALL)
    with ThreadPoolExecutor(JOBS) as pool:
        said = dict(zip(order, pool.map(lambda k: part(out, k, parts[k]), order), strict=True))
    counts: Counter[tuple[str, str]] = Counter()
    different: list[str] = []
    for k, mine in enumerate(parts):
        asked = [(r, x) for r in mine for x in r.names]
        assert len(said[k]) == len(asked), k
        for (r, x), got in zip(asked, said[k], strict=True):
            kind, reply = want.pop((r.key, x))
            counts[r.group, "a result" if kind == "yes" else "open" if " is open " in reply else "complete"] += 1
            if got != reply:
                counts[r.group, "different"] += 1
                different.append(f"{r.key}, {x}\n  recorded: {reply.splitlines()[-2]}\n  now:      {got.splitlines()[-2]}")
    assert not want
    kinds = ("a result", "complete", "open", "different")
    print(f"{'group':8s} " + " ".join(f"{x:>10s}" for x in kinds))
    for g in dict.fromkeys(g for g, _ in counts):
        print(f"{g:8s} " + " ".join(f"{counts[g, x]:10d}" for x in kinds))
    print("\n".join(different))
    if different:
        sys.exit(1)


if __name__ == "__main__":
    main(sys.argv[1:])
