#!/usr/bin/env python3
"""Step M202A: `#logic_neg_find` for queries whose names have unknowns of their own. PROTOCOL.md has the rules.

    python3 scripts/m202a/measure.py make              # writes HeldLocal.lean, the queries of step M202; then `lake build` here
    python3 scripts/m202a/measure.py time DIR REPEAT   # the 187 requests of step M202, in one process; REPEAT is 0 to 2
    python3 scripts/m202a/measure.py asked DIR         # steps M170's and M174's 877 requests, both ways, each once; three processes
    python3 scripts/m202a/measure.py sweep DIR         # step M143A's 941 requests, both ways, each once; three processes
    python3 scripts/m202a/measure.py pack DIR          # every record, compressed, into data/
    python3 scripts/m202a/measure.py tables DIR        # the tables of the report; DIR may be scripts/m202a/data

The queries, their truth, the runs and the program that reads a reply back are step M202's."""

from __future__ import annotations

import importlib.util
import statistics
import sys
from collections import defaultdict
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
WAYS = {"before": "#m202a_before", "now": "#logic_neg_find", "before again": "#m202a_before"}


def load(name: str, path: Path) -> Any:
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec and spec.loader
    module: Any = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


M202 = load("m202_measure", HERE.parent / "m202" / "measure.py")
# Step M202's runs, with this step's build, commands and place for the records.
M202.HERE = M202.M170A.HERE = M202.M179.HERE = M202.M190.HERE = HERE
M202.WAYS = M202.M179.WAYS = M202.M190.WAYS = WAYS
RECORDS = HERE.parent / "m202" / "data"


def make() -> None:
    M202.make()
    path = HERE / "HeldLocal.lean"
    path.write_text(path.read_text().replace("import Cleap.Bridge.M202Find\n", "import Cleap.Bridge.NegFind\n"))


def study(out: Path) -> None:
    """The command beside step M202's private one, whose records are in its directory. The times are of two runs on two days."""

    def runs(place: Path) -> dict[tuple[str, str], list[dict[str, Any]]]:
        by = defaultdict(list)
        for r in [r for p in sorted(place.glob("time-*.jsonl")) for r in M202.M143.load(p)] or M202.M143.load(place / "time.jsonl"):
            if r["way"] == "now":
                by[r["set"], r["request"]].append(r)
        return by

    ours, theirs = runs(out), runs(RECORDS)
    assert ours.keys() == theirs.keys()
    other = [k for k in ours if M202.end(ours[k][0]["text"]) != M202.end(theirs[k][0]["text"])]
    words = [k for k in ours if ours[k][0]["text"] != theirs[k][0]["text"].replace("#m202_find", "#logic_neg_find")]
    print(f"\n## Beside step M202's private command\n\nanother end: {len(other)} {other or ''}\nanother text: {len(words)}, {'; '.join(f'{s} {k}' for s, k in words)}")
    beats = [sum(statistics.median(r["beats"] for r in rs) for rs in x.values()) for x in (theirs, ours)]
    print(f"kilo-heartbeats of all: {beats[0]:.0f} there, {beats[1]:.0f} here")


def tables(out: Path) -> None:
    M202.tables(out)
    study(out)


def main(args: list[str]) -> None:
    match args:
        case ["make"]:
            make()
        case ["tables", directory]:
            tables(Path(directory).resolve())
        case [("time" | "asked" | "sweep" | "pack"), *_]:
            M202.main(args)
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
