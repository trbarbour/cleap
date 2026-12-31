#!/usr/bin/env python3
"""Step M201A: replies of `#logic_neg_show (explaining)`, compared with the records of steps M184 and M201, and the time of its explanations.

    python3 scripts/m201a/check.py replies DIR      # asks the command, four processes at once, and prints the counts
    python3 scripts/m201a/check.py time DIR         # one process alone, five rounds, medians; writes times.jsonl
    python3 scripts/m201a/check.py times FILE       # the table of times

`replies` asks step M184's 2,145 requests (those with a choice are among step M201's) and step M201's others, with the word and without. With the word the reply has to be the one without it, and then the recorded explanation. For evidence with a part for each alternative that is step M201's,
and else step M184's. Both were compared with trying every case without Lean. `time` asks the 28 requests with a sum that step M201 timed, and every tenth of the 281 that step M191 explained.
First build the clients that `scripts/m201/Sums.lean` imports, `Cleap.Bridge.NegFind`, and `lake build Ways` in `scripts/m191`.
"""

from __future__ import annotations

import importlib.util
import json
import sys
from collections import Counter
from pathlib import Path
from statistics import median
from typing import Any

SCRIPTS = Path(__file__).resolve().parent.parent
SLOWER = 100
"""Milliseconds. An explanation that takes more is named."""


def load(step: str, file: str) -> Any:
    spec = importlib.util.spec_from_file_location(f"{step}_{file}", SCRIPTS / step / f"{file}.py")
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[f"{step}_{file}"] = module
    spec.loader.exec_module(module)
    return module


M191A = load("m191a", "check")
M201 = load("m201", "run")
M184A = M191A.M184A
M184A.HEAD = "import Cleap.Bridge.M201Client\n" + M184A.HEAD


def explained(said: str) -> bool:
    return said.startswith("how much is excluded: ")


def many(r: dict[str, Any]) -> bool:
    """Whether the evidence has a part for each alternative."""
    return bool(r["kinds"]) and not r["kinds"][0].startswith("whole ")


def cases() -> list[Any]:
    whole = [c for c in M191A.cases() if c.group.startswith("no choice")]
    # Step M201 asked step M191's requests again, also those without evidence for alternatives.
    again = {c.key for c in whole}
    out = list(whole)
    for a, r in zip(M201.asks(), M191A.record("m201"), strict=True):
        assert a.key == r["key"]
        said = r["said"] if many(r) else M191A.ABSENCE if r["kinds"] else M191A.NO_EVIDENCE
        assert many(r) or r["kinds"] in ([], ["whole absence"]), a.key
        if a.key not in again:
            out.append(M191A.Case(a.key, a.lean(), said, M191A.group(said, many(r))))
    return out


def replies(out: Path) -> None:
    asked = cases()
    said = M184A.everywhere(M184A.ROOT, out, [c.lean for c in asked], ("", "(explaining) "))
    # Lean ends each message with a line end.
    wrong = [f"{c.key}:\n{more}" for c, (plain, more) in zip(asked, said, strict=True) if more != f"{plain.rstrip(chr(10))}\n{c.said}\n"]
    for name, n in sorted(Counter(c.group for c in asked).items()):
        print(f"{name}: {n}")
    print(f"requests: {len(asked)}, not as recorded: {len(wrong)}" + "".join(f"\n  {x}" for x in wrong[:10]))
    if wrong:
        sys.exit(1)


def timed() -> list[tuple[int, Any]]:
    record = {r["index"]: r for r in M191A.record("m201")}
    sums = [x for x in M201.timed() if explained(record[x[0]]["said"]) and not explained(record[x[0]]["before"])]
    return sums + [x for x in enumerate(M201.asks()) if explained(record[x[0]]["before"])][::10]


def time(out: Path) -> None:
    chosen = timed()
    text = "import Ways\nimport Cleap.Bridge.M201Client\nopen Cleap.Bridge.NegTable\n" + "".join(f'm191_time "{i}" 5 {a.lean()}\n' for i, a in chosen)
    M201.M191.HERE = SCRIPTS / "m191"
    M201.M191.record(out / "times.jsonl", chosen, M201.M191.lean(out, "time", text))


def times(path: Path) -> None:
    rows = [json.loads(x) for x in path.read_text().splitlines()]
    assert [r["index"] for r in rows] == [i for i, _ in timed()]
    before = {r["index"]: explained(r["before"]) for r in M191A.record("m201")}
    print("ms, median of five: middle, 95 of 100, slowest")
    for name, old in (("a sum, explained now", False), ("explained before", True)):
        mine = [r for r in rows if before[r["index"]] is old]
        for word, field in (("the reply", "plainUs"), ("the explanation", "moreUs")):
            ys = sorted(median(r[field]) / 1000 for r in mine)
            print(f"  {name}, {len(mine)} requests, {word}: {median(ys):.0f}, {ys[len(ys) * 95 // 100]:.0f}, {ys[-1]:.0f}")
    slow = sorted(((median(r["moreUs"]) / 1000, r["key"]) for r in rows if median(r["moreUs"]) > 1000 * SLOWER), reverse=True)
    print(f"explanations over {SLOWER} ms: {len(slow)}" + "".join(f"\n  {k}: {t:.0f}" for t, k in slow))


def main(args: list[str]) -> None:
    match args:
        case [("replies" | "time") as what, directory]:
            out = Path(directory).resolve()
            out.mkdir(parents=True, exist_ok=True)
            {"replies": replies, "time": time}[what](out)
        case ["times", file]:
            times(Path(file))
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
