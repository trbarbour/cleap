#!/usr/bin/env python3
"""Step M167: how one chosen input has to change, as PROTOCOL.md describes.

    python3 scripts/m167/run.py ask DIR [GROUP]    # writes DIR/runs.jsonl, one line for each request; with GROUP, only the groups that start with it
    python3 scripts/m167/run.py time DIR [COUNT]   # writes DIR/times.jsonl, one process; with COUNT, only so many requests of each group
    python3 scripts/m167/run.py tables FILE [TIMES]  # judges every line without Lean, and prints the report's tables

First `lake build` in the project and here.
"""

from __future__ import annotations

import importlib.util
import json
import os
import subprocess
import sys
from collections import Counter
from collections.abc import Iterable, Iterator
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from statistics import median
from typing import TYPE_CHECKING, Any

HERE = Path(__file__).resolve().parent
M157 = HERE.parent / "m157"
JOBS = os.cpu_count() or 1
WANTED = 0.95
AMOUNTS = ("exactly", "short", "open")
AFTER = range(1, 61)
"""How far beyond today's number `never` is tried."""
OPENED = "open Cleap.Std (N)\nopen Cleap.Bridge.NegTable Cleap.Bridge.LU1Client Cleap.Bridge.LU3Client Cleap.Bridge.M148Client\n"
HEAD = "import Repairs\nimport Cleap.Bridge.LU1Client\nimport Cleap.Bridge.LU3Client\nimport Cleap.Bridge.M148Client\n"


def load() -> Any:
    """Step M157's program, for its requests and its count of plans."""
    spec = importlib.util.spec_from_file_location("m157_run", M157 / "run.py")
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules["m157_run"] = module
    spec.loader.exec_module(module)
    return module


if TYPE_CHECKING:
    Ask = Any
old = load()


def shift_possible(back: tuple[int, ...]) -> bool:
    budget, need = back
    return 5 * -(-need // 2) <= budget


def shifts() -> Iterator[Ask]:
    for need in range(1, 13):
        for budget in range(31):
            if not shift_possible((budget, need)):
                yield old.Ask("shifts", f"need={need} budget={budget}", f"shifts.replyAny (Request.any (shifts.input {need} {budget})) {old.RUN}", ("budget", "need"), (budget, need), shift_possible)


def asks() -> list[Ask]:
    """Step M157's requests at their old places, so that its record can be read beside this one, and the shifts."""
    return [*old.asks(), *shifts()]


def lean(out: Path, name: str, text: str) -> str:
    path = out / f"{name}.lean"
    path.write_text(text)
    r = subprocess.run(["lake", "env", "lean", "-Dbackward.match.sparseCases=false", str(path)], cwd=HERE, capture_output=True, text=True, check=False)
    if r.returncode:
        print(name, r.stdout[-2000:], r.stderr[-2000:], file=sys.stderr)
    return r.stdout


def record(path: Path, chosen: list[tuple[int, Ask]], said: str) -> None:
    replies = {int(r["key"]): r["reply"] for x in said.splitlines() if x.startswith("M167\t") for r in [json.loads(x.removeprefix("M167\t"))]}
    if missing := [a.key for i, a in chosen if i not in replies]:
        sys.exit(f"no line for {missing}")
    path.write_text("".join(json.dumps({"index": i, "group": a.group, "key": a.key, **replies[i]}, ensure_ascii=False) + "\n" for i, a in chosen))
    print(f"{len(chosen)} requests")


def ask(out: Path, group: str) -> None:
    chosen = [(i, a) for i, a in enumerate(asks()) if a.group.startswith(group) and a.group != "places"]
    files = {f"ask{part}": HEAD + OPENED + "".join(f'{a.declared}m167_ask "{i}" {a.lean}\n' for i, a in chosen[part::JOBS]) for part in range(JOBS)}
    with ThreadPoolExecutor(JOBS) as pool:
        said = "".join(pool.map(lambda f: lean(out, *f), files.items()))
    record(out / "runs.jsonl", chosen, said)


def time(out: Path, count: int) -> None:
    chosen: list[tuple[int, Ask]] = []
    text = HEAD + OPENED
    for group, name in (("new desks", "budget"), ("new weeks", "adaWeek")):
        for i, a in [x for x in enumerate(asks()) if x[1].group == group][:count]:
            chosen.append((i, a))
            text += f'm167_time "{i}" {a.names.index(name)} {a.lean}\n'
    record(out / "times.jsonl", chosen, lean(out, "time", text))


def judge(a: Ask, e: dict[str, Any]) -> str:
    """What is wrong with one end, by looking for results without Lean. Empty if nothing is."""
    i, today, way = e["input"], a.today[e["input"]], 1 if e["up"] else -1

    def at(n: int) -> bool:
        return n >= 0 and bool(a.possible((*a.today[:i], n, *a.today[i + 1:])))

    match e["how"]:
        case "exactly":
            n = e["number"]
            if (n - today) * way <= 0:
                return "not in this direction"
            if any(at(today + way * k) for k in range((n - today) * way - 1, -1, -1)[:200]):
                return "a nearer number has a result"
            if not at(n) and not a.boxed:
                return "no result at this number"
        case "never":
            if any(at(today + way * k) for k in AFTER):
                return "a number in this direction has a result"
        case "today":
            return "" if at(today) else "no result today"
    return ""


def against(e: dict[str, Any], was: dict[str, Any]) -> str:
    """What contradicts step M157's record for the same input and direction."""
    way, n = 1 if e["up"] else -1, e["number"]
    if was["how"] == "exactly" and (e["how"], n) != ("exactly", was["number"]):
        return f"{e['how']} {n}, but it was exactly {was['number']}"
    if was["how"] == "never" and e["how"] != "never":
        return f"{e['how']} {n}, but it was never"
    if was["how"] in ("short", "open") and e["how"] in ("exactly", "atLeast") and (n - was["number"]) * way < 0:
        return f"{e['how']} {n}, but {was['number']} was a bound"
    return ""


def kind(how: str) -> str:
    return how if how in (*AMOUNTS, "never", "atLeast", "today") else "unused" if how.startswith("(noInput") else "stopped" if how.startswith("stopped") else "fault" if how.startswith("fault") else "withheld"


def tables(path: Path, times: Path | None) -> None:
    every = asks()
    rows = [json.loads(x) for x in path.read_text().splitlines()]
    before = {r["index"]: r for r in map(json.loads, (M157 / "runs.jsonl").read_text().splitlines())}
    wrong: list[str] = []
    turned: Counter[tuple[str, str, str]] = Counter()
    others: Counter[str] = Counter()
    print(f"{'group':10s} {'asked':>5s} {'yes':>4s} {'other':>5s} {'no':>4s} {'differ':>6s} | {'exactly':>7s} {'never':>6s} {'atLeast':>7s} {'stopped':>7s} | {'inputs':>6s} {'M157':>5s} {'now':>5s} | requests with an exact repair, M157 and now | searches, ms for one repair: median, 95%, most")
    for group in dict.fromkeys(r["group"] for r in rows):
        mine = [r for r in rows if r["group"] == group]
        ends: Counter[str] = Counter()
        spent: list[int] = []
        searches: list[int] = []
        covered = [0, 0, 0]
        exact = [0, 0]
        for r in mine:
            a, was = every[r["index"]], before.get(r["index"])
            assert (a.group, a.key) == (r["group"], r["key"])
            if r["said"] not in ("yes", "no"):
                others[f"{group}: {r['said'][:110]}"] += 1
            elif bool(a.possible(a.today)) != (r["said"] == "yes") and not (a.boxed and r["said"] == "yes"):
                wrong.append(f"{group}, {a.key}: says {r['said']}")
            if was is not None and was["said"] != r["said"]:
                others[f"{group}: {was['said'][:60]} with 1,024 bits, {r['said'][:60]} now"] += 1
            earlier = {e["input"]: e for e in was["endings"]} if was else {}
            for o in r.get("old", ()):
                e = earlier.get(o["input"])
                turned[group, "M157's bound with other limits", "same" if e and (e["atLeast"], e["number"]) == (o["atLeast"], o["number"]) and kind(e["how"]) != "withheld" else "another"] += 1
            for i in sorted({e["input"] for e in r.get("endings", ())}):
                pair = [e for e in r["endings"] if e["input"] == i]
                covered[0] += 1
                covered[1] += i in earlier and earlier[i]["how"] in AMOUNTS
                covered[2] += any(e["how"] == "exactly" for e in pair)
                for e in pair:
                    ends[kind(e["how"])] += 1
                    spent.append(e["ms"])
                    searches.append(e["searches"])
                    problem = judge(a, e) or ("refused" if e["how"].startswith("fault") else "")
                    if i in earlier and earlier[i]["how"] in (*AMOUNTS, "never") and earlier[i]["atLeast"] == e["up"]:
                        problem = problem or against(e, earlier[i])
                    if problem:
                        wrong.append(f"{group}, {a.key}, {a.names[i]} {'up' if e['up'] else 'down'}: {problem}")
                if i in earlier:
                    turned[group, kind(earlier[i]["how"]), " and ".join(sorted({kind(e["how"]) for e in pair}))] += 1
            exact[0] += any(e["how"] == "exactly" for e in earlier.values()) and r["said"] == "no"
            exact[1] += any(e["how"] == "exactly" for e in r.get("endings", ()))
        said = Counter(r["said"] if r["said"] in ("yes", "no") else "other" for r in mine)
        spent.sort()
        print(f"{group:10s} {len(mine):5d} {said['yes']:4d} {said['other']:5d} {said['no']:4d} {sum(r['differs'] for r in mine):6d} | {ends['exactly']:7d} {ends['never']:6d} {ends['atLeast']:7d} {ends['stopped']:7d} | "
              f"{covered[0]:6d} {covered[1]:5d} {covered[2]:5d} | {exact[0]:4d} {exact[1]:4d} | {median(searches):.0f} {max(searches)}, {median(spent):.0f} {spent[len(spent) * 95 // 100]} {spent[-1]}")
        if group in ("new desks", "new weeks") and ends["exactly"] + ends["never"] < WANTED * len(spent):
            print(f"  under {WANTED:.0%}")
    print("\nhow step M157's ends for an input turned out (up and down together):")
    for (group, was_, now), n in sorted(turned.items()):
        print(f"  {n:5d} {group}: {was_} -> {now}")
    print("\nno answer, or another one than with 1,024 bits:")
    for way, n in sorted(others.items()):
        print(f"  {n:4d} {way}")
    if times:
        time_table([json.loads(x) for x in times.read_text().splitlines()])
    print(f"\nwrong: {len(wrong)}" + "".join(f"\n  {x}" for x in wrong))
    if wrong:
        sys.exit(1)


def time_table(rows: list[dict[str, Any]]) -> None:
    def shown(xs: Iterable[float]) -> str:
        ys = sorted(xs)
        return f"{median(ys):6.0f} {ys[len(ys) * 95 // 100]:6.0f} {ys[-1]:6.0f}"

    print("\nms, median of five: middle request, 95%, slowest")
    for group in dict.fromkeys(r["group"] for r in rows):
        mine = [r for r in rows if r["group"] == group]
        for part in ("plain", "up", "down"):
            print(f"  {group}, {part:5s} {shown(median(r[part]) / 1e6 for r in mine)}")
    print("\nrepairs that take more than 100 ms on top of the plain reply, ms up and down:")
    for r in rows:
        up, down = (median(r[part]) / 1e6 for part in ("up", "down"))
        if max(up, down) > 100:
            print(f"  {r['group']}, {r['key']}: {up:.0f} {down:.0f}")


def main(args: list[str]) -> None:
    match args:
        case ["ask", out, *group]:
            Path(out).mkdir(parents=True, exist_ok=True)
            ask(Path(out).resolve(), "".join(group))
        case ["time", out, *count]:
            Path(out).mkdir(parents=True, exist_ok=True)
            time(Path(out).resolve(), int(count[0]) if count else old.HELD)
        case ["tables", path, *times]:
            tables(Path(path), Path(times[0]) if times else None)
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
