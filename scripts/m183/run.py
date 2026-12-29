#!/usr/bin/env python3
"""Step M183: a second change under a first one, where the query names its sums, as PROTOCOL.md describes.

    python3 scripts/m183/run.py ask DIR [GROUP]   # writes DIR/runs.jsonl, one line for each question; with GROUP, only that group
    python3 scripts/m183/run.py time DIR          # writes DIR/times.jsonl, one process, five rounds
    python3 scripts/m183/run.py tables FILE [TIMES]  # judges every line without Lean, and prints the report's tables

First `lake build Cleap.Bridge.M172Client Cleap.Bridge.M183Client` in the project and `lake build` here.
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
SEED = 183
FAR = 120
PRICES = 400
"""`shift` counts money: 12 hours cost 215, which is more than `FAR`."""
HEAD = "import Named\nopen Cleap.Std Cleap.Bridge.NegTable Cleap.Bridge.LU3Client Cleap.Bridge.M172Client\n"
CLIENT = "Cleap.Bridge.M183Client."
DESK = "Cleap.Bridge.M171Client."

Point = tuple[int, ...]


def load(step: str) -> Any:
    """The program of an earlier step, for its queries and its judge."""
    name = f"{step}_run"
    spec = importlib.util.spec_from_file_location(name, HERE.parent / step / "run.py")
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


@dataclass(frozen=True)
class Ask:
    group: str
    names: tuple[str, ...]
    """The last public input first, which is Lean's count. So are the numbers of a point."""
    today: Point
    first: int
    to: int
    second: int
    lean: Callable[[Point], str]
    possible: Callable[[Point], bool]
    form: str = ""
    """The same questions with another form have to get the same answers."""
    declared: str = ""
    settled: bool = True
    far: int = FAR

    @property
    def given(self) -> Point:
        return (*self.today[: self.first], self.to, *self.today[self.first + 1 :])

    @property
    def key(self) -> str:
        return f"{self.group} {self.form} {' '.join(map(str, self.today))} {self.names[self.first]}:={self.to} {self.names[self.second]}" if self.group != "M172" else f"{self.form} {self.names[self.first]}:={self.to} {self.names[self.second]}"

    def expected(self) -> tuple[str, str]:
        def at(n: int) -> bool:
            return self.possible((*self.given[: self.second], n, *self.given[self.second + 1 :]))

        t = self.today[self.second]
        if at(t):
            return "enough", "enough"
        up = next((n for n in range(t + 1, max(t + 1, self.far) + 1) if at(n)), None)
        down = next((n for n in range(t - 1, -1, -1) if at(n)), None)
        return "never" if up is None else f"exactly {up}", "never" if down is None else f"exactly {down}"


def asked(query: str, p: Point) -> str:
    """A request for any result of a query, with the numbers in the public order."""
    return f"({query}.replyAny (Request.any ({query}.input {' '.join(map(str, reversed(p)))})) {DESK}run)"


def named(group: str, query: str, form: str, names: tuple[str, ...], possible: Callable[[Point], bool], questions: list[tuple[Point, int, int, int]], declared: str = "", settled: Callable[[Point], bool] = lambda _: True, far: int = FAR) -> list[Ask]:
    """`names`, the points and `possible` have the public order. The positions in `questions` too."""
    last = len(names) - 1

    def turned(p: Point) -> bool:
        return possible(p[::-1])

    out = []
    for n, (p, j, b, i) in enumerate(questions):
        given = (*p[:j], b, *p[j + 1 :])
        out.append(Ask(group, names[::-1], p[::-1], last - j, b, last - i, lambda q: asked(query, q), cache(turned), form, "" if n else declared, settled(given), far))
    return out


def old() -> list[Ask]:
    """Step M172's questions, with the place of each in its record."""
    return [Ask("M172", a.names, a.today, a.first, a.to, a.second, a.lean, a.possible, a.group, far=a.today[a.second] + 60) for a in load("m172").asks()]


def asks() -> list[Ask]:
    m171 = load("m171")
    out = old()
    points: tuple[Point, ...] = ((7, 10, 5), (9, 13, 2), (3, 6, 2), (8, 11, 0), (9, 9, 0))
    changes: list[tuple[Point, int, int, int]] = [(p, j, p[j] + d, i) for p in points for j in range(3) for d in (-2, -1, 1, 3) if p[j] + d >= 0 for i in range(3) if i != j]
    for form in ("shared", "written", "explicit"):
        out += named("desk", DESK + form, form, ("needMon", "budget", "lead"), m171.desk, changes)
    for group, q in [*(("random", q) for q in m171.queries()), *(("steps", q) for q in m171.steps())]:
        rng = random.Random(f"{SEED} {q.name}")
        where = m171.points(q)[:2]
        two = {(p, j): rng.sample([b for b in range(13) if b != p[j]], 2) for p in where for j in (0, 1)}
        for form in ("shared", "written", "explicit"):
            questions = [(p, j, b, 1 - j) for (p, j), bs in two.items() for b in bs[: 2 if form == "shared" else 1]]
            out += named(group, f"{q.name}_{form}", f"{q.name}_{form}", q.inputs, q.possible, questions, q.lean(form), q.settled)
    for name, names, possible, today in CLIENTS:
        rng = random.Random(f"{SEED} {name}")
        out += named(name, CLIENT + name, "", names, possible, [(p, j, b, i) for p in today for j, i in product(range(len(names)), repeat=2) if i != j for b in rng.sample([b for b in range(13) if b != p[j]], 4)], far=PRICES if name == "shift" else FAR)
    return out


def twice(p: Point) -> bool:
    each, most, need = p
    return any(2 * (x + each) <= most and need <= x + each for x in range(5))


def cancels(p: Point) -> bool:
    _, lo, hi = p
    return lo <= hi


def seesaw(p: Point) -> bool:
    left, right = p
    return any(x + left <= 6 and right <= 2 * x + 3 for x in range(7))


def shift(p: Point) -> bool:
    hours, money = p
    return any(15 * a + 20 * b <= money and hours <= a + b for a in range(6) for b in range(money // 20 + 1))


def crates(p: Point) -> bool:
    size, lid = p
    return lid <= 4 and any(6 * x + lid == size for x in (1, 2, 3))


CLIENTS: tuple[tuple[str, tuple[str, ...], Callable[[Point], bool], tuple[Point, ...]], ...] = (
    ("twice", ("each", "most", "need"), twice, ((1, 6, 7), (5, 8, 3), (0, 12, 9), (6, 11, 2))),
    ("cancels", ("extra", "lo", "hi"), cancels, ((2, 7, 4), (0, 3, 1), (9, 12, 0), (5, 5, 4))),
    ("seesaw", ("left", "right"), seesaw, ((6, 6), (7, 7), (5, 8), (9, 1), (4, 9), (8, 8))),
    ("shift", ("hours", "money"), shift, ((8, 100), (3, 40), (12, 5), (1, 0))),
    ("crates", ("size", "lid"), crates, ((9, 5), (8, 1), (0, 0), (20, 1), (11, 11), (12, 1))),
)
"""The names and points in the public order."""


def command(i: int, a: Ask, rounds: int) -> str:
    return f'{a.declared}m183_ask "{i}" {rounds} {a.first} {a.to} {a.second} ({a.lean(a.today)}) ({a.lean(a.given)})\n'


def lean(out: Path, name: str, text: str) -> str:
    path = out / f"{name}.lean"
    path.write_text(text)
    # What was said is kept in a file, so that a run that stops can be looked at.
    r = subprocess.run(["lake", "env", "lean", "-Dbackward.match.sparseCases=false", str(path)], cwd=HERE, capture_output=True, text=True, check=False)
    (out / f"{name}.out").write_text(r.stdout)
    if r.returncode:
        print(name, r.stdout[-2000:], r.stderr[-2000:], file=sys.stderr)
    return r.stdout


def record(path: Path, chosen: list[tuple[int, Ask]], said: str) -> None:
    replies = {int(r["key"]): r["reply"] for x in said.splitlines() if x.startswith("M183\t") for r in [json.loads(x.removeprefix("M183\t"))]}
    if missing := [a.key for i, a in chosen if i not in replies]:
        sys.exit(f"no line for {len(missing)} questions, first {missing[:3]}")
    path.write_text("".join(json.dumps({"index": i, "key": a.key, **replies[i]}, ensure_ascii=False) + "\n" for i, a in chosen))
    print(f"{len(chosen)} questions")


def ask(out: Path, group: str) -> None:
    chosen = [(i, a) for i, a in enumerate(asks()) if a.group.startswith(group)]
    # The questions about a generated query stay together, since the first of them declares it.
    blocks: list[list[tuple[int, Ask]]] = []
    for i, a in chosen:
        if a.declared or not blocks or a.group not in ("random", "steps"):
            blocks.append([])
        blocks[-1].append((i, a))
    files = {f"ask{part}": HEAD + "".join(command(i, a, 1) for b in blocks[part::JOBS] for i, a in b) for part in range(JOBS)}
    with ThreadPoolExecutor(JOBS) as pool:
        said = "".join(pool.map(lambda f: lean(out, *f), files.items()))
    record(out / "runs.jsonl", chosen, said)


def time(out: Path) -> None:
    every = list(enumerate(asks()))
    before = {json.loads(x)["index"] for x in (HERE.parent / "m172" / "times.jsonl").read_text().splitlines()}
    chosen = [x for x in every if x[0] in before]
    for g in ("desk", "twice", "shift", "crates"):
        chosen += [x for x in every if x[1].group == g][::10]
    record(out / "times.jsonl", chosen, lean(out, "time", HEAD + "".join(command(i, a, 5) for i, a in chosen)))


def pair(s: dict[str, Any]) -> tuple[str, str]:
    return s["up"], s["less"]


def tables(path: Path, times: Path | None) -> None:
    every = asks()
    rows = [json.loads(x) for x in path.read_text().splitlines()]
    before = [json.loads(x) for x in (HERE.parent / "m172" / "runs.jsonl").read_text().splitlines()]
    wrong: list[str] = []
    kinds: dict[str, Counter[str]] = {}
    forms: dict[tuple[object, ...], set[tuple[str, str]]] = {}
    right = {r["index"]: every[r["index"]].expected() for r in rows}
    given: dict[tuple[object, ...], list[int]] = {}
    for r in rows:
        a = every[r["index"]]
        given.setdefault((a.group, a.form, a.today, a.first, a.second), []).append(r["index"])
    said = {r["index"]: pair(r["new"]) for r in rows}
    made = seen = 0
    grows: list[str] = []
    for r in rows:
        i, a = r["index"], every[r["index"]]
        assert a.key == r["key"]
        k = kinds.setdefault(a.group, Counter())
        k["asked"] += 1
        got = pair(r["new"])
        if r["today"] != "no":
            wrong.append(f"{a.key}: today's request says {r['today']}")
        if got != right[i]:
            wrong.append(f"{a.key}: {got}, not {right[i]}")
        if not a.settled:
            wrong.append(f"{a.key}: numbers up to {a.far} aren't enough to judge it")
        if a.group == "M172" and pair(before[i]) != got:
            wrong.append(f"{a.key}: {got}, but recorded {pair(before[i])}")
        if r["old"] is not None:
            k["read by step M172"] += 1
            if pair(r["old"]) != got:
                wrong.append(f"{a.key}: {got}, but step M172's reader {pair(r['old'])}")
        again = ("enough", "enough") if r["again"]["said"] == "yes" else pair(r["again"])
        k["again"] += again == got and r["line"]
        if again != got or not r["line"]:
            wrong.append(f"{a.key}: {got}, but written again {again}, line the same: {r['line']}")
        t = a.today[a.second]
        near = [abs(int(w.split()[1]) - t) for w in got if w.startswith("exactly")]
        k["enough" if got[0] == "enough" else "none" if not near else "one" if len(near) == 1 else "tie" if near[0] == near[1] else "two"] += 1
        if a.group in ("desk", "random", "steps"):
            forms.setdefault((a.group, a.form.split("_")[0] if a.group != "desk" else "", a.today, a.first, a.to, a.second), set()).add(got)
        for other in given[a.group, a.form, a.today, a.first, a.second]:
            if right[other] != right[i]:
                made += 1
                seen += said[other] != right[i]
            # A larger first change in the same direction, and the second one needs more.
            f, u, v = a.today[a.first], a.to, every[other].to
            if (f < u < v or v < u < f) and distance(right[i], t) < distance(right[other], t):
                k["grows"] += 1
                grows.append(f"{a.key} needs {distance(right[i], t):.0f}, with {v} {distance(right[other], t):.0f}")
    print(f"{'group':8s} {'asked':>5s} | {'first is enough':>15s} {'one direction':>13s} {'both':>5s} {'both, as far':>12s} {'no number':>9s} | {'read by step M172':>17s} {'the same written again':>22s}")
    for g, k in kinds.items():
        print(f"{g:8s} {k['asked']:5d} | {k['enough']:15d} {k['one']:13d} {k['two']:5d} {k['tie']:12d} {k['none']:9d} | {k['read by step M172']:17d} {k['again']:22d}")
    print(f"\nquestions in three forms: {sum(len(x) > 0 for x in forms.values())}, with different answers: {sum(len(x) > 1 for x in forms.values())}")
    print(f"answers to the same question with another first number, where the truth is another: {made}, noticed: {seen}")
    print(f"\npairs of questions where a larger first change makes the second larger: {len(grows)}" + "".join(f"\n  {x}" for x in grows[:: max(1, len(grows) // 8)]))
    if times:
        time_table([(every[r["index"]], r) for r in map(json.loads, times.read_text().splitlines())])
    print(f"\nwrong: {len(wrong)}" + "".join(f"\n  {x}" for x in wrong))
    if wrong:
        sys.exit(1)


def distance(p: tuple[str, str], t: int) -> float:
    """How far the nearest number is. Only for the count of questions where a larger first change doesn't help."""
    if p[0] == "enough":
        return 0
    return min((abs(int(w.split()[1]) - t) for w in p if w.startswith("exactly")), default=float("inf"))


def time_table(rows: list[tuple[Ask, dict[str, Any]]]) -> None:
    def shown(xs: list[float]) -> str:
        ys = sorted(xs)
        return f"{median(ys):6.0f} {ys[len(ys) * 95 // 100]:6.0f} {ys[-1]:6.0f}"

    def ms(s: dict[str, Any]) -> float:
        return float(median(s["us"])) / 1000

    print("\nms, median of five: middle, 95%, slowest")
    for g in dict.fromkeys(a.group for a, _ in rows):
        mine = [r for a, r in rows if a.group == g]
        print(f"  {g:7s} {len(mine):2d} questions    {shown([ms(r['new']) for r in mine])}")
        if both := [r for r in mine if r["old"]]:
            print(f"          step M172, {len(both):2d}  {shown([ms(r['old']) for r in both])}, paired {shown([ms(r['new']) - ms(r['old']) for r in both])}")
        print(f"          written again  {shown([ms(r['again']) for r in mine])}")
    slow = [(ms(r["new"]) - ms(r["old"]), a.key) for a, r in rows if r["old"] and ms(r["new"]) - ms(r["old"]) > 100]
    print(f"\nmore than 100 ms slower than step M172's reader: {len(slow)}" + "".join(f"\n  {k}: {d:.0f}" for d, k in slow))
    late = [(ms(r["new"]), a.key) for a, r in rows if ms(r["new"]) > 1000]
    print(f"over a second: {len(late)}" + "".join(f"\n  {k}: {d:.0f}" for d, k in late))


def main(args: list[str]) -> None:
    match args:
        case ["ask", out, *group]:
            Path(out).mkdir(parents=True, exist_ok=True)
            ask(Path(out).resolve(), "".join(group))
        case ["time", out]:
            Path(out).mkdir(parents=True, exist_ok=True)
            time(Path(out).resolve())
        case ["tables", path, *times]:
            tables(Path(path), Path(times[0]) if times else None)
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
