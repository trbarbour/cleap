#!/usr/bin/env python3
"""Step M220A: the command with step M220's rule. PROTOCOL.md has the rules.

    python3 scripts/m220a/measure.py run KIND DIR   # near, six, ordinary, constructed, more or held
    python3 scripts/m220a/measure.py time DIR       # one process, with nothing else running
    python3 scripts/m220a/measure.py pack DIR
    python3 scripts/m220a/measure.py tables DIR     # DIR or data. Ends with an error if a rule says stop

First `lake build` in scripts/m197. JOBS is the number of processes. A file that is finished isn't run again."""

from __future__ import annotations

import importlib.util
import lzma
import statistics
import sys
from collections import defaultdict
from pathlib import Path
from typing import Any

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
OLD = HERE.parent / "m220"


def load(name: str, path: Path) -> Any:
    sys.path.insert(0, str(path.parent))
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    sys.path.pop(0)
    return module


M220 = load("m220_measure", OLD / "measure.py")
M197, M212 = M220.M197, M220.M212
verdict, text = M197.verdict, M197.text
SIDES = ("share", "command")
WIDE = ("_12_0", "_16_0", "_16_15")
"""More than eight alternatives: the fast way isn't asked."""
SETS: dict[str, list[Any]] = {k: [(r, ns) for r, ns in some if not (k == "held" and r.key.endswith(WIDE))] for k, (some, _) in M220.SETS.items()}
M220.SETS = {k: (some, SIDES) for k, some in SETS.items()}


def second(key: str) -> bool:
    """The query has an alternative that only the second reading has."""
    return key.startswith("second")


def timed(out: Path) -> None:
    at = {(r["key"], r["side"]): r for r in M197.records(OLD / "data", "again") if r["limit"] == 10_000}
    keys = {k for k, _ in at}
    some = [r for r, _ in SETS["six"] if r.key in keys]
    M197.lean(out, "warm", some[:1], (10_000,), SIDES)
    M197.write(out / "time.jsonl", M197.lean(out, "time-10", some, (10_000,), ("share", "command", "command", "share") * 2 + ("share", "command")))


def pack(out: Path) -> None:
    (HERE / "data").mkdir(exist_ok=True)
    for name in (*SETS, "time"):
        (HERE / "data" / f"{name}.jsonl.xz").write_bytes(lzma.compress((out / f"{name}.jsonl").read_bytes(), preset=9 | lzma.PRESET_EXTREME))


def tables(out: Path) -> None:
    stop: list[str] = []
    for name, some in SETS.items():
        at = M212.index(M197.records(out, name))
        old = {(r["key"], r["limit"]): r for r in M197.records(OLD / "data", name) if r["side"] == "spare"}
        runs = [(r.key, n) for r, ns in some for n in ns]
        right = {r.key: r.right for r, _ in some}
        assert len(at) == len(runs) * len(SIDES), name
        wrong = [t for t, r in at.items() if "open" not in (verdict(r), right[t[0]]) and verdict(r) != right[t[0]]]
        won, lost = M220.compare(at, runs, *SIDES)
        print(f"## {name}: {len(some)} requests, {len(runs)} pairs with a limit\n\nwrong: {wrong or 'none'}")
        print(f"answers before {sum(verdict(at[k, n, 'share']) != 'open' for k, n in runs)}, now {sum(verdict(at[k, n, 'command']) != 'open' for k, n in runs)}; won {len(won)}, lost {M220.named(lost)}")
        other = [(k, n) for k, n in runs if verdict(at[k, n, "command"]) != verdict(old[k, n])]
        words = [(k, n) for k, n in runs if (k, n) not in other and text(at[k, n, "command"]) != text(old[k, n])]
        print(f"another verdict than step M220's copy: {M220.named(other)}\n    of these won {sum(verdict(old[t]) == 'open' for t in other)}\nthe same verdict in other words: {M220.named(words)}\n")
        stop += ["wrong"] * bool(wrong) + ["lost"] * bool(lost) + ["copy"] * any(not second(k) for k, _ in other)
        if name == "constructed":
            for k in ("second_held0_easy", "second_held3_easy", "second_held0_named", "second_held3_named"):
                had = {s: [n for a, n in runs if a == k and verdict(at[k, n, s]) != "open"] for s in SIDES}
                before = [n for a, n in runs if a == k and verdict(old[k, n]) != "open"]
                print(f"{k}: first answer with step M220's copy at {before[0]:,}, now {had['command'][0]:,} ({had['share'][0]:,} without this step); without an answer after that: {[n for a, n in runs if a == k and n > had['command'][0] and n not in had['command']] or 'none'}")
            print()
    if any(out.glob("time.*")):
        got: dict[tuple[str, str], list[int]] = defaultdict(list)
        for r in M197.records(out, "time"):
            got[r["key"], r["side"]].append(r["us"])
        ms = {t: statistics.median(xs) / 1000 for t, xs in got.items()}
        keys = sorted({k for k, _ in ms})
        d = sorted(((ms[k, "command"] - ms[k, "share"], k) for k in keys), reverse=True)
        print(f"## Times at 10,000, medians of five, {len(keys)} requests\n\nbefore {sum(ms[k, 'share'] for k in keys) / 1000:.1f} s, now {sum(ms[k, 'command'] for k in keys) / 1000:.1f} s; more than 100 ms slower: " + (", ".join(f"{k} {ms[k, 'share']:.0f} -> {ms[k, 'command']:.0f}" for x, k in d if x > 100) or "none") + f"; more than 100 ms faster: {sum(x < -100 for x, _ in d)}")
    if stop:
        sys.exit(f"STOP: {', '.join(sorted(set(stop)))}")


def main(args: list[str]) -> None:
    match args:
        case ["run", kind, d] if kind in SETS:
            Path(d).mkdir(parents=True, exist_ok=True)
            M220.run(Path(d).resolve(), kind)
        case ["time" | "pack" | "tables" as kind, d]:
            {"time": timed, "pack": pack, "tables": tables}[kind](Path(d).resolve())
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
