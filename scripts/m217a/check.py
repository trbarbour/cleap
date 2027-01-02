#!/usr/bin/env python3
"""Step M217A: replies of `#logic_neg_find`, letter for letter against the records of step M217 and of the steps before, and its times. PROTOCOL.md has the rules.

    python3 scripts/m217a/check.py new DIR            # step M217's 1,963 requests
    python3 scripts/m217a/check.py lines DIR          # step M198A's 2,089 lines
    python3 scripts/m217a/check.py plain DIR          # the 1,818 plain requests that step M202A recorded; three processes; first `lake build` in scripts/m202a
    python3 scripts/m217a/check.py low DIR BEFORE     # three requests at low limits
    python3 scripts/m217a/check.py time DIR BEFORE    # the eight requests and the sample of step M217, four processes one after the other, nothing else running
    python3 scripts/m217a/check.py times DIR          # the tables of that run again
    python3 scripts/m217a/check.py four DIR BEFORE    # the four requests that `time` names as slower, in eight processes

BEFORE is a checkout of the main before this step, with `lake build Cleap.Bridge.NegFind Cleap.Bridge.AddRefRec Cleap.Tests.M178Tests` done; do the same here. For `lines` also build the clients that `scripts/m198/Trial.lean` imports. JOBS processes, four unless it is set."""

from __future__ import annotations

import importlib.util
import json
import statistics
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
SCRIPTS = HERE.parent
ROOT = SCRIPTS.parent
FOUR = ("after third 7 8 change", "fresh idle_match 3 2 plain", "fresh both_match 3 any change", "fresh second 6 3 change")
ORDER = ("before", "after", "after", "before")
LOW = {"second_held0_easy": range(5400, 9001, 200), "second_held3_easy": range(8200, 12001, 200), "second_held0_named": range(10200, 12001, 200)}


def load(name: str, path: Path) -> Any:
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec and spec.loader
    module: Any = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


STUDY = load("m217_measure", SCRIPTS / "m217" / "measure.py")
CHECK, M211 = STUDY.CHECK, STUDY.M211
DATA = SCRIPTS / "m217" / "data"
# The requests go to the command itself, by step M211A's `m211_ask`.
M211.HERE = SCRIPTS / "m211a"


def same(title: str, pairs: list[tuple[str, str, str]]) -> bool:
    other = [x for x in pairs if x[1] != x[2]]
    print(f"{title}: {len(pairs)} requests, {len(pairs) - len(other)} the same, {len(other)} DIFFERENT")
    for k, was, now in other[:10]:
        print(f"  {k}\n  recorded: {was}\n  now:      {now}")
    return not other


def new(out: Path) -> bool:
    ok = True
    for name, title in (("ask", "step M217"), ("again", "its numbers, asked directly")):
        held = M211.records(DATA, name)
        M211.many(out, name, [STUDY.keyed(k) for k in held])
        now = M211.records(out, name)
        assert now.keys() == held.keys()
        ok &= same(title, [(k, held[k]["sides"]["quick"]["text"], now[k]["now"]) for k in held])
    return ok


def low(out: Path, before: Path) -> bool:
    falls = load("m212_falls", SCRIPTS / "m212" / "falls.py")
    asks = {r.key: r for r in falls.requests()}
    head = "import Cleap.Bridge.NegFind\nimport Cleap.Tests.M178Tests\nopen Cleap.Std (N)\nopen Cleap.Bridge\nopen Cleap.Bridge.NegTable\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n"

    def one(job: tuple[str, str]) -> list[str]:
        side, key = job
        texts = [x for x in vars(asks[key]).values() if isinstance(x, str)]
        text = head + next(x for x in texts if "@[logic]" in x) + "\n"
        ask = next(x for x in texts if "replyAny" in x)
        lines = []
        for n in LOW[key]:
            text += f"set_option maxHeartbeats {n} in\n#logic_neg_find {ask}\n"
            lines.append(text.count("\n"))
        path = out / f"low_{side}_{key}.lean"
        path.write_text(text)
        ran = subprocess.run(["lake", "env", "lean", "--json", "-Dbackward.match.sparseCases=false", str(path)], cwd=before if side == "before" else ROOT, capture_output=True, text=True, check=False)
        got: dict[int, str] = {}
        for m in map(json.loads, ran.stdout.splitlines()):
            if (at := m["pos"]["line"]) in lines:
                assert at not in got, path
                got[at] = "stop" if m["severity"] == "error" else "result" if m["data"].startswith("has a result") else "open"
        assert len(got) == len(lines), f"{path}: {ran.stdout[:2000]}"
        return [got[n] for n in lines]

    jobs = [(side, key) for key in LOW for side in ("before", "after")]
    with ThreadPoolExecutor(M211.JOBS) as pool:
        got = dict(zip(jobs, pool.map(one, jobs), strict=True))
    lost = False
    print("request | version | maxHeartbeats with a result | with an open reply | with a stop")
    for (side, key), said in got.items():
        print(f"{key} | {side} | " + " | ".join(" ".join(str(n) for n, x in zip(LOW[key], said, strict=True) if x == kind) or "none" for kind in ("result", "open", "stop")))
        lost |= side == "after" and any(a == "result" != b for a, b in zip(got["before", key], said, strict=True))
    print("a result that is lost: " + ("SOME" if lost else "none"))
    return not lost


def time(out: Path, before: Path) -> bool:
    asked = [STUDY.keyed(k) for name in ("eight", "time") for k in M211.records(DATA, name)]
    some = list({r.key: r for r in asked}.values())
    for k, side in enumerate(ORDER):
        M211.ROOT = before if side == "before" else ROOT
        got = M211.run(out, f"time{k}", [(r, r.lean) for r in some], 2)
        (out / f"time{k}.jsonl").write_text("".join(json.dumps({**x, "side": side}, ensure_ascii=False) + "\n" for x in got))
    return times(out)


def times(out: Path) -> bool:
    runs = [M211.records(out, f"time{k}") for k in range(len(ORDER))]
    keys, held = list(runs[0]), {**M211.records(DATA, "time"), **M211.records(DATA, "eight")}

    def ms(side: str, k: str, rounds: slice = slice(None)) -> float:
        return float(statistics.median(u for r, s in zip(runs, ORDER, strict=True) if s == side for u in r[k]["us"][rounds])) / 1000

    eight = list(M211.records(DATA, "eight"))
    print("request | milliseconds before | after")
    for k in eight:
        print(f"{k} | {ms('before', k):.0f} | {ms('after', k):.0f}")
    print("\nset | requests | before: median, ninth tenth, longest | after")
    for title in ("change", "plain"):
        mine = [k for k in keys if k.endswith(title) and k not in eight]
        print(f"{title} | {len(mine)} | " + " | ".join(STUDY.tail([ms(s, k) for k in mine]) for s in ("before", "after")))
    for what, rounds in (("medians of four", slice(None)), ("first times", slice(1))):
        diff = {k: ms("after", k, rounds) - ms("before", k, rounds) for k in keys}
        slower = [f"{k} {d:.0f}" for k, d in diff.items() if d > 100]
        print(
            f"after less before, {what}: median {statistics.median(diff.values()):.0f}, from {min(diff.values()):.0f} to {max(diff.values()):.0f}; more than 100 ms slower: {', '.join(slower) or 'none'}"
        )
    return same("the sample", [(f"{k}, {s}", held[k]["sides"]["quick"]["text"], r[k]["now"]) for r, s in zip(runs, ORDER, strict=True) for k in keys])


def four(out: Path, before: Path) -> bool:
    got: dict[tuple[str, str], list[list[int]]] = {}
    for k, side in enumerate(ORDER * 2):
        M211.ROOT = before if side == "before" else ROOT
        for x in M211.run(out, f"four{k}", [(r, r.lean) for r in map(STUDY.keyed, FOUR)], 5):
            got.setdefault((x["key"], side), []).append(x["us"])
    print("request | milliseconds before: median of twenty, first times | after")
    for key in FOUR:
        print(
            f"{key} | " + " | ".join(f"{statistics.median(u for us in got[key, s] for u in us) / 1000:.0f}, {statistics.median(us[0] for us in got[key, s]) / 1000:.0f}" for s in ("before", "after"))
        )
    return True


def main(args: list[str]) -> None:
    match args:
        case [("new" | "lines" | "plain" | "times") as what, directory]:
            out = Path(directory).resolve()
            out.mkdir(parents=True, exist_ok=True)
            ok = {"new": new, "lines": CHECK.lines, "plain": CHECK.plain, "times": times}[what](out)
        case [("low" | "time" | "four") as what, directory, before]:
            out = Path(directory).resolve()
            out.mkdir(parents=True, exist_ok=True)
            ok = {"low": low, "time": time, "four": four}[what](out, Path(before).resolve())
        case _:
            sys.exit(__doc__)
    if not ok:
        sys.exit(1)


if __name__ == "__main__":
    main(sys.argv[1:])
