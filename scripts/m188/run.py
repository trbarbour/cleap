#!/usr/bin/env python3
"""Step M188: how an input has to change so that one requested number is a result, as PROTOCOL.md describes.

    python3 scripts/m188/run.py ask DIR           # writes DIR/runs.jsonl, one line for each request
    python3 scripts/m188/run.py again DIR         # asks `#logic_neg_find` again with each new number, and with the one before it, and writes DIR/again.jsonl
    python3 scripts/m188/run.py time DIR          # writes DIR/times.jsonl, one process, five rounds
    python3 scripts/m188/run.py tables FILE [AGAIN TIMES]  # judges every line without Lean, and prints the report's tables

First `lake build Cleap.Bridge.M188Client Cleap.Bridge.M171Client` in the project and `lake build` here. `again` reads the `runs.jsonl` beside this file.
"""

from __future__ import annotations

import importlib.util
import json
import os
import random
import subprocess
import sys
from collections import Counter
from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from functools import cache
from itertools import product
from pathlib import Path
from statistics import median
from typing import Any

HERE = Path(__file__).resolve().parent
JOBS = os.cpu_count() or 1
SEED = 188
HEAD = "import Fixed\nopen Cleap.Std Cleap.Bridge.NegTable\n"
PART = 60
"""Requests in one file."""

Point = tuple[int, ...]
Results = frozenset[tuple[int, int]]
"""An alternative and a result that it has."""


def load() -> Any:
    """Step M180's program, for its generated queries and its judge."""
    spec = importlib.util.spec_from_file_location("m180_run", HERE.parent / "m180" / "run.py")
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules["m180_run"] = module
    spec.loader.exec_module(module)
    return module


M180 = load()
FAR: int = M180.FAR


@dataclass(frozen=True)
class Ask:
    group: str
    name: str
    declared: str
    space: str
    inputs: tuple[str, ...]
    today: Point
    value: int
    at: Callable[[Point], Results]
    count: int
    settled: bool = True

    @property
    def key(self) -> str:
        return f"{self.name} {' '.join(map(str, self.today))} = {self.value}"

    def lean(self, today: Point) -> str:
        q = self.space + self.name
        return f"{q}.reply (.value ({q}.input {' '.join(map(str, today))}) (.ofNat {self.value})) Cleap.Bridge.M180Client.run"

    def ways(self, p: Point) -> frozenset[int]:
        """The alternatives with the requested number."""
        return frozenset(w for w, v in self.at(p) if v == self.value)


def generated(q: Any) -> Callable[[Point], Results]:
    """Every result of a query of step M180, by trying all unknowns."""
    @cache
    def at(today: Point) -> Results:
        env = dict(zip(q.inputs, today, strict=True))
        out: set[tuple[int, int]] = set()
        for ys in product(range(q.most + 1), repeat=len(q.unknowns)):
            v = env | dict(zip(q.unknowns, ys, strict=True))

            def holds(gs: Any, v: dict[str, int] = v) -> bool:
                return all((x := q.value(a, v)) <= (y := q.value(b, v)) and (r == "≤" or x == y) for a, r, b in gs)

            if holds(q.shared):
                out |= {(w, q.value((r, 0), v)) for w, (gs, r) in enumerate(q.ways) if holds(gs)}
        return frozenset(out)

    return at


def ride(p: Point) -> Results:
    people, most = p
    return frozenset({(0, v) for v in range(3, most + 1) if people <= 7 * v} | {(1, 2 * v) for v in range(most + 1) if people <= 4 * v})


def boxes(p: Point) -> Results:
    return frozenset({(0, x) for x in (1, 2, 3) if 6 * x == p[0]} | {(1, 2 * x) for x in (1, 2) if 10 * x == p[0]})


def turned(p: Point) -> Results:
    return frozenset((1 - w, v) for w, v in boxes(p))


def rest(p: Point) -> Results:
    return frozenset({(0, p[0] - 3)} if p[0] >= 3 else set()) | frozenset({(1, p[0] - 5)} if p[0] >= 5 else set()) | frozenset({(2, 0)} if p[0] == 0 else set())


def total(p: Point) -> Results:
    need, cap = p
    return frozenset((0, n) for n in range(need, 2 * cap + 1))


def pair_up(p: Point) -> Results:
    lo, hi = p
    out: set[tuple[int, int]] = set()
    for a in range(hi + 1):
        for second in (0, 1):
            t = 2 * (a + 3 * second)
            if lo <= t and t + a <= hi:
                out |= {(2 * second, t)} | ({(2 * second + 1, t + a + 3)} if a + 3 <= 4 else set())
    return frozenset(out)


def eight(p: Point) -> Results:
    return frozenset((i, t) for i, w in enumerate(product((0, 1), repeat=3)) for a in range(3) for b in range(6) if p[0] <= (t := b * sum(w) + a * (3 - sum(w))))


def stop(name: str) -> Callable[[Point], Results]:
    def at(p: Point) -> Results:
        if name == "alone":
            return frozenset((1, v) for v in range(p[0], FAR + 1)) if p[0] >= 9 else frozenset()
        return frozenset((0 if name == "lateLast" else 1, v) for v in range(p[0], 4))

    return at


def shared(p: Point) -> Results:
    need, budget, lead = p
    return frozenset((0, mon + tue) for mon in range(need, 9) for tue in range(4, 7) if mon + tue <= budget and mon <= tue + lead)


def values(name: str, at: Callable[[Point], Results], p: Point) -> list[int]:
    """Two results of other points that aren't results here, one result of this point, and one number that no point near has. Fixed by the place."""
    rng = random.Random(f"{SEED} {name} {p}")
    here = {v for _, v in at(p)}
    near = {v for i in range(len(p)) for n in range(31) for _, v in at((*p[:i], n, *p[i + 1:]))}
    away = sorted(near - here)
    none = next(v for v in range(FAR) if v not in near | here)
    return sorted({*rng.sample(away, min(2, len(away))), *rng.sample(sorted(here), min(1, len(here))), none})


def asks() -> list[Ask]:
    out: list[Ask] = []
    client, new = "Cleap.Bridge.M180Client.", "Cleap.Bridge.M188Client."

    def put(group: str, name: str, inputs: tuple[str, ...], points: list[Point], at: Callable[[Point], Results], count: int, space: str, every: range | None = None, declared: str = "", settled: Callable[[Point], bool] = lambda _: True) -> None:
        for p in points:
            for v in every or values(name, at, p):
                out.append(Ask(group, name, "" if out and out[-1].name == name else declared, space, inputs, p, v, at, count, settled(p)))

    # All sizes and all numbers: here the plain replies are the whole re-entry.
    put("boxes", "boxes", ("size",), [(n,) for n in range(23)], boxes, 2, client, range(6))
    put("turned", "turned", ("size",), [(n,) for n in range(23)], turned, 2, new, range(6))
    put("rest", "rest", ("stock",), [(n,) for n in range(12)], rest, 3, new, range(8))
    put("total", "total", ("need", "cap"), list(product((0, 3, 6, 9), (0, 2, 4))), total, 1, new)
    put("ride", "ride", ("people", "most"), list(product((0, 8, 13, 20), range(1, 6))), ride, 2, client)
    put("odd", "odd", ("extra",), [(n,) for n in range(3)], lambda _: frozenset(), 2, client)
    put("pairUp", "pairUp", ("lo", "hi"), list(product((0, 5, 8, 11), (0, 5, 9, 12))), pair_up, 4, client)
    put("eight", "eight", ("lo",), [(n,) for n in range(0, 21, 4)], eight, 8, client)
    for q in M180.STOPS:
        put("stops", q, ("need",), [(n,) for n in (4, 6, 8, 11)], stop(q), 2, client)
    put("stops", "nearer", ("need",), [(n,) for n in (4, 6, 8, 11)], stop("nearer"), 2, new, range(4))
    for group, q in [*(("random", q) for q in M180.queries()), *(("steps", q) for q in M180.steps())]:
        put(group, q.name, q.inputs, M180.points(q), generated(q), len(q.ways), "", declared=q.lean(), settled=q.settled)
    put("shared", "shared", ("needMon", "budget", "lead"), list(product((3, 7, 9), (3, 9, 13), (0, 2))), shared, 1, "Cleap.Bridge.M171Client.")
    return out


def lean(out: Path, name: str, text: str) -> str:
    path = out / f"{name}.lean"
    path.write_text(text)
    r = subprocess.run(["lake", "env", "lean", "-Dbackward.match.sparseCases=false", str(path)], cwd=HERE, capture_output=True, text=True, check=False)
    if r.returncode:
        print(name, r.stdout[-2000:], r.stderr[-2000:], file=sys.stderr)
    return r.stdout


def parts(every: list[Ask], picked: list[int]) -> list[list[int]]:
    """Files of about `PART` requests. The requests of a query stay together."""
    out: list[list[int]] = [[]]
    for i in picked:
        if len(out[-1]) >= PART and every[out[-1][-1]].name != every[i].name:
            out.append([])
        out[-1].append(i)
    return out


def declared(every: list[Ask], mine: list[int]) -> str:
    """The generated queries that these requests are about."""
    text = {a.name: a.declared for a in every if a.declared}
    return "".join(text[n] for n in dict.fromkeys(every[i].name for i in mine) if n in text)


def record(path: Path, every: list[Ask], picked: list[int], said: str) -> None:
    replies = {int(r["key"]): r["reply"] for x in said.splitlines() if x.startswith("M188\t") for r in [json.loads(x.removeprefix("M188\t"))]}
    if missing := [every[i].key for i in picked if i not in replies]:
        sys.exit(f"no line for {missing}")
    path.write_text("".join(json.dumps({"index": i, "key": every[i].key, **replies[i]}, ensure_ascii=False) + "\n" for i in picked))
    print(f"{len(picked)} requests")


def ask(out: Path) -> None:
    every = asks()
    picked = list(range(len(every)))
    files = {f"ask{k}": HEAD + declared(every, mine) + "".join(f'm188_ask "{i}" 1 {every[i].lean(every[i].today)}\n' for i in mine) for k, mine in enumerate(parts(every, picked))}
    with ThreadPoolExecutor(JOBS) as pool:
        said = "".join(pool.map(lambda f: lean(out, *f), files.items()))
    record(out / "runs.jsonl", every, picked, said)


def changes(a: Ask, r: dict[str, Any]) -> list[tuple[Point, str]]:
    """Each changed request with what the command has to say to it: `yes` with the new number, and `no` with the one before it, if that isn't today's."""
    out: list[tuple[Point, str]] = []
    for x in r["inputs"]:
        place = len(a.inputs) - 1 - x["input"]
        for up, d in ((True, x["up"]), (False, x["less"])):
            if d["n"] is not None:
                before = d["n"] - 1 if up else d["n"] + 1
                out.append(((*a.today[:place], d["n"], *a.today[place + 1:]), "yes"))
                if d["kind"] == "exactly" and before != a.today[place]:
                    out.append(((*a.today[:place], before, *a.today[place + 1:]), "no"))
    return out


def again(out: Path) -> None:
    every = asks()
    todo = {(r["index"], p): want for r in map(json.loads, (HERE / "runs.jsonl").read_text().splitlines()) for p, want in changes(every[r["index"]], r)}
    files: dict[str, tuple[list[tuple[int, Point]], str]] = {}
    for k, mine in enumerate(parts(every, sorted({i for i, _ in todo}))):
        keys = [(i, p) for i in mine for j, p in todo if j == i]
        files[f"again{k}"] = (keys, HEAD + declared(every, mine) + "".join(f'#print "M188"\n#logic_neg_find {every[i].lean(p)}\n' for i, p in keys) + '#print "M188"\n')

    def one(name: str) -> list[str]:
        keys, text = files[name]
        # What a declaration prints comes before the first mark.
        said = lean(out, name, text).split("M188\n")[1:-1]
        assert len(said) == len(keys)
        return [json.dumps({"index": i, "key": every[i].key, "today": p, "want": todo[i, p], "first": s.split("\n")[0]}, ensure_ascii=False) for (i, p), s in zip(keys, said, strict=True)]

    with ThreadPoolExecutor(JOBS) as pool:
        rows = [x for xs in pool.map(one, files) for x in xs]
    (out / "again.jsonl").write_text("\n".join(rows) + "\n")
    print(f"{len(rows)} changed requests")


def time(out: Path) -> None:
    every = asks()
    picked = [i for i, a in enumerate(every) if a.group not in ("random", "steps", "turned", "odd") and not a.ways(a.today)][::6]
    record(out / "times.jsonl", every, picked, lean(out, "time", HEAD + "".join(f'm188_ask "{i}" 5 {every[i].lean(every[i].today)}\n' for i in picked)))


def tables(path: Path, more: list[Path]) -> None:
    every = asks()
    rows = [json.loads(x) for x in path.read_text().splitlines()]
    assert [r["index"] for r in rows] == list(range(len(every)))
    wrong: list[str] = []
    missed: list[str] = []
    kinds: dict[str, Counter[str]] = {}
    made = seen = ties = later = further = as_near = 0
    plain: dict[tuple[str, Point, int], str] = {(every[r["index"]].name, every[r["index"]].today, every[r["index"]].value): r["said"] for r in rows}
    reentered = 0
    for r in rows:
        a = every[r["index"]]
        assert a.key == r["key"]
        ways = cache(a.ways)
        k = kinds.setdefault(a.group, Counter())
        k["asked"] += 1
        k[r["said"]] += 1
        if r["said"] == "table" and a.group == "stops" and not ways(a.today):
            continue
        if r["said"] not in ("yes", "no") or (r["said"] == "yes") != bool(ways(a.today)):
            wrong.append(f"{a.group}, {a.key}: says {r['said']}")
        if not a.settled:
            wrong.append(f"{a.group}, {a.key}: numbers up to {FAR} aren't enough to judge it")
        for x in r["inputs"]:
            place = len(a.inputs) - 1 - x["input"]  # the last public one first

            def at(n: int, a: Ask = a, place: int = place) -> Point:
                return (*a.today[:place], n, *a.today[place + 1:])

            for up, said in ((True, x["up"]), (False, x["less"])):
                numbers = range(a.today[place] + 1, FAR + 1) if up else range(a.today[place] - 1, -1, -1)
                right = next((M180.Truth(n, w) for n in numbers if (w := ways(at(n)))), M180.Truth(None, frozenset()))
                name = f"{a.group}, {a.key}, {a.inputs[place]} {'up' if up else 'down'}"
                wrong += [f"{name}: {b}" for b in M180.judge(a, place, up, said, right)]
                k[said["kind"]] += 1
                for bad in M180.changed(said, a.count) if said["kind"] in ("exactly", "never") else []:
                    if bad["kind"] == "exactly" and bad["n"] == right.n and bad["way"] in right.ways:
                        continue  # A tie: that is right too.
                    made += 1
                    seen += bool(M180.judge(a, place, up, bad, right))
                if said["kind"] not in ("exactly", "never"):
                    missed.append(f"{name}: {said['kind']} {said['n']}, at least {said['least']}, open {[w + 1 for w in said['open_']]}; right is {right.n}")
                if said["kind"] == "exactly":
                    ties += len(right.ways) > 1
                    later += said["way"] != min(right.ways)
                    # The nearest number for any result, by trying them. Where there is a result today, that is no change.
                    any_ = a.today[place] if a.at(a.today) else next(n for n in numbers if a.at(at(n)))
                    further += any_ != said["n"]
                    as_near += any_ == said["n"]
                    if (any_ > said["n"]) == up and any_ != said["n"]:
                        wrong.append(f"{name}: nearer than for any result")
                if a.group in ("boxes", "turned", "rest"):
                    # Without the results from above: only what the command says to each number.
                    asked = [n for n in numbers if (a.name, at(n), a.value) in plain]
                    first = next((n for n in asked if plain[a.name, at(n), a.value] == "yes"), None)
                    reentered += len(asked)
                    if not (said["n"] == first if first is not None else said["kind"] == "never" or said["n"] not in asked):
                        wrong.append(f"{name}: the plain replies say {first}")
    print(f"{'group':8s} {'asked':>5s} {'yes':>4s} {'no':>4s} {'table':>5s} | {'exactly':>7s} {'never':>6s} {'enough':>6s} {'atLeast':>7s} {'other':>6s}")
    whole: Counter[str] = Counter()
    for k in kinds.values():
        whole.update(k)
    for g, k in [*kinds.items(), ("all", whole)]:
        other = sum(n for x, n in k.items() if x not in ("asked", "yes", "no", "table", "exactly", "never", "enough", "atLeast"))
        print(f"{g:8s} {k['asked']:5d} {k['yes']:4d} {k['no']:4d} {k['table']:5d} | {k['exactly']:7d} {k['never']:6d} {k['enough']:6d} {k['atLeast']:7d} {other:6d}")
    print(f"\nexact answers where several alternatives are nearest: {ties}; one that isn't the first of them is named: {later}")
    print(f"exact answers further than for any result: {further}; as near: {as_near}")
    print(f"plain replies read for `boxes`, `turned` and `rest`: {reentered}")
    print(f"wrong answers made for a control: {made}, noticed: {seen}")
    if more:
        back = [json.loads(x) for x in more[0].read_text().splitlines()]
        said_ = {"yes": "has a result: ", "no": "this value is excluded"}
        bad_ = [r for r in back if not r["first"].startswith(said_[r["want"]] + (str(every[r["index"]].value) if r["want"] == "yes" else ""))]
        print(f"asked again with the new number: {sum(r['want'] == 'yes' for r in back)}, with the one before it: {sum(r['want'] == 'no' for r in back)}, another reply than it has to be: {len(bad_)}")
        for r in bad_:
            (missed if "asked the query" in r["first"] or r["first"].startswith("undecided") else wrong).append(f"again {r['key']} at {r['today']}: {r['first']}, not {r['want']}")
    if len(more) > 1:
        time_table([(every[r["index"]], r) for r in map(json.loads, more[1].read_text().splitlines())])
    print(f"\nneither exact nor never: {len(missed)}" + "".join(f"\n  {x}" for x in missed))
    print(f"\nwrong: {len(wrong)}" + "".join(f"\n  {x}" for x in wrong[:40]))
    if wrong:
        sys.exit(1)


def time_table(rows: list[tuple[Ask, dict[str, Any]]]) -> None:
    def shown(xs: list[float]) -> str:
        ys = sorted(xs)
        return f"{median(ys):6.0f} {ys[len(ys) * 95 // 100]:6.0f} {ys[-1]:6.0f}" if ys else ""

    print("\nms, median of five: middle, 95%, slowest")
    for g in dict.fromkeys(a.group for a, _ in rows):
        mine = [(a, r) for a, r in rows if a.group == g and r["inputs"]]
        inputs = [median(x["us"]) / 1000 for _, r in mine for x in r["inputs"]]
        print(f"  {g:7s} {len(inputs):3d} inputs  plain reply {shown([median(r['plainUs']) / 1000 for _, r in mine])}   one input {shown(inputs)}")
    late = sorted(((median(x["us"]) / 1000, a.key, a.inputs[len(a.inputs) - 1 - x["input"]]) for a, r in rows for x in r["inputs"]), reverse=True)
    print(f"inputs over 100 ms: {sum(t > 100 for t, _, _ in late)} of {len(late)}")
    for t, key, name in late:
        if t > 100:
            print(f"  {key}, {name}: {t:.0f}")


def main(args: list[str]) -> None:
    match args:
        case [("ask" | "again" | "time") as what, out]:
            Path(out).mkdir(parents=True, exist_ok=True)
            {"ask": ask, "again": again, "time": time}[what](Path(out).resolve())
        case ["tables", path, *more]:
            tables(Path(path), [Path(x) for x in more])
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
