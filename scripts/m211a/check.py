#!/usr/bin/env python3
"""Step M211A: replies of `#logic_neg_find`, letter for letter against the records of step M211 and of the steps before. PROTOCOL.md has the rules.

    python3 scripts/m211a/check.py new DIR      # step M211's 1,610 requests
    python3 scripts/m211a/check.py lines DIR    # step M198A's 2,089 lines, with `scripts/m198a/check.py`
    python3 scripts/m211a/check.py plain DIR    # the 1,818 plain requests that step M202A recorded; three processes; first `lake build` in scripts/m202a
    python3 scripts/m211a/check.py time DIR     # step M211's sample, one process, nothing else running, four rounds
    python3 scripts/m211a/check.py times DIR    # the tables of that run again

JOBS processes, four unless it is set. First `lake build Cleap.Bridge.NegFind`, and for `lines` the clients that `scripts/m198/Trial.lean` imports."""

from __future__ import annotations

import importlib.util
import json
import re
import statistics
import subprocess
import sys
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
SCRIPTS = HERE.parent


def load(name: str, path: Path) -> Any:
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec and spec.loader
    module: Any = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


def named(was: str, now: str) -> bool:
    """Whether `now` is `was` with names in place of `unknown N`. In one alternative each number stands for one name."""
    a, b = was.splitlines(), now.splitlines()
    if len(a) != len(b):
        return False
    names: dict[str, str] = {}
    for x, y in zip(a, b, strict=True):
        if x.startswith("alternative"):
            names = {}
        parts = re.split(r"(unknown \d+)", x)
        groups = [k for k in parts if k.startswith("unknown ")]
        m = re.fullmatch("".join(r"([^\W\d][\w.#]*)" if k in groups else re.escape(k) for k in parts), y)
        if m is None or any(names.setdefault(k, v) != v for k, v in zip(groups, m.groups(), strict=True)):
            return False
    return True


def compare(title: str, pairs: list[tuple[str, str, str]]) -> bool:
    """Prints the counts for (request, recorded, now), and whether nothing is wrong."""
    renamed = [k for k, was, now in pairs if was != now and named(was, now)]
    wrong = [(k, was, now) for k, was, now in pairs if was != now and not named(was, now)]
    print(f"{title}: {len(pairs)} requests, {len(pairs) - len(renamed) - len(wrong)} the same, {len(renamed)} with names for `unknown N`, {len(wrong)} DIFFERENT")
    for k, was, now in wrong[:10]:
        print(f"  {k}\n  recorded: {was}\n  now:      {now}")
    return not wrong


def study() -> Any:
    """Step M211's program, with the command itself."""
    m = load("m211_measure", SCRIPTS / "m211" / "measure.py")
    m.HERE = HERE
    return m


def new(out: Path) -> bool:
    m, ok = study(), True
    held = m.records(SCRIPTS / "m211" / "data", "ask")
    m.many(out, "ask", m.requests())
    asked = m.records(out, "ask")
    assert asked.keys() == held.keys()
    ok &= compare("step M211", [(k, held[k]["now"], asked[k]["now"]) for k in held])
    held = m.records(SCRIPTS / "m211" / "data", "again")
    m.again(out)
    asked = m.records(out, "again")
    assert asked.keys() == held.keys()
    return ok & compare("its numbers, asked directly", [(k, held[k]["now"], asked[k]["now"]) for k in held])


def lines(out: Path) -> bool:
    try:
        load("m198a_check", SCRIPTS / "m198a" / "check.py").main([str(out)])
    except SystemExit as e:
        print(e)
        return False
    return True


def plain(out: Path) -> bool:
    place, ok = SCRIPTS / "m202a", True
    m = load("m202a_measure", place / "measure.py")

    def texts(where: Path, what: str) -> dict[str, str]:
        path = where / f"{what}.jsonl"
        return {r["key"]: json.dumps(r.get("text", r.get("said")), ensure_ascii=False) for r in m.M202.M143.load(path) if r["side"] == "now"}

    for what in ("asked", "sweep"):
        subprocess.run([sys.executable, "measure.py", what, str(out)], cwd=place, check=True, stdout=subprocess.DEVNULL)
        was, now = texts(place / "data", what), texts(out, what)
        assert was.keys() == now.keys()
        ok &= compare(f"step M202A's {what}", [(k, was[k], now[k]) for k in was])
    return ok


def time(out: Path) -> bool:
    study().timed(out)
    return times(out)


def times(out: Path) -> bool:
    m = study()
    now, held = m.records(out, "time"), m.records(SCRIPTS / "m211" / "data", "time")
    assert now.keys() == held.keys()

    def ms(us: list[int]) -> float:
        return statistics.median(us) / 1000

    before, trial = ({k: ms(held[k]["us"][j]) for k in held} for j in (0, 1))
    here = {k: ms(now[k]["us"]) for k in held}
    print("milliseconds, medians | requests | before | the study's command | the command")
    for title in ("change", "plain"):
        keys = [k for k in held if k.endswith(title)]
        print(f"{title} | {len(keys)} | " + " | ".join(f"{statistics.median(x[k] for k in keys):.0f}" for x in (before, trial, here)))
    # Requests that this step's code doesn't touch: the same reply in the same time from both commands of the study.
    control = [k for k in held if held[k]["before"] == held[k]["now"] and abs(before[k] - trial[k]) < 12]
    rest = [k for k in held if k not in control]
    day = statistics.median(here[k] / trial[k] for k in control)
    print(
        f"the command beside the study's, medians of the ratio: {day:.2f} for {len(control)} requests that the second reading doesn't change, {statistics.median(here[k] / trial[k] for k in rest):.2f} for the other {len(rest)}"
    )
    print(f"more than 100 ms slower after division by {day:.2f}: " + (", ".join(f"{k} ({trial[k]:.0f}, {here[k] / day:.0f})" for k in held if here[k] / day - trial[k] > 100) or "none"))
    slower = sorted((here[k] - trial[k], k) for k in held if here[k] - trial[k] > 100)
    print(f"more than 100 ms slower than the study's command: {len(slower)}" + "".join(f"\n  {k}: {trial[k]:.0f}, now {here[k]:.0f}" for _, k in slower))
    longest = max(held, key=lambda k: here[k])
    print(f"the longest: {longest}, {here[longest]:.0f} ms")
    return compare("the sample", [(k, held[k]["now"], now[k]["now"]) for k in held])


def main(args: list[str]) -> None:
    match args:
        case [("new" | "lines" | "plain" | "time" | "times") as what, directory]:
            out = Path(directory).resolve()
            out.mkdir(parents=True, exist_ok=True)
            if not {"new": new, "lines": lines, "plain": plain, "time": time, "times": times}[what](out):
                sys.exit(1)
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
