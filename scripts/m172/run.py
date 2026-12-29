#!/usr/bin/env python3
"""Step M172: how a second input has to change once a first one is changed by hand, as PROTOCOL.md describes.

    python3 scripts/m172/run.py ask DIR           # writes DIR/runs.jsonl, one line for each question
    python3 scripts/m172/run.py time DIR          # writes DIR/times.jsonl, one process, five rounds
    python3 scripts/m172/run.py tables FILE [TIMES]  # judges every line without Lean, and prints the report's tables

First `lake build Cleap.Bridge.M172Client` in the project and `lake build` here.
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
from pathlib import Path
from statistics import median
from typing import Any

HERE = Path(__file__).resolve().parent
M167 = HERE.parent / "m167"
JOBS = os.cpu_count() or 1
SEED = 172
UNHELPFUL = 20
"""For each desk, so many questions where no number of the second input helps."""
FAR = 60
"""How far beyond today's number `never` is tried. No hour count or need of a desk goes beyond 28, and its budget not beyond 84."""
DESKS = (424, 427, 428, 439, 452, 472)
"""Their places in step M167's record."""
HEAD = "import Seconds\nopen Cleap.Std (N)\nopen Cleap.Bridge.NegTable Cleap.Bridge.LU3Client Cleap.Bridge.M172Client\n"

Point = tuple[int, ...]


def load() -> Any:
    """Step M167's program, for its desks and its count of plans."""
    spec = importlib.util.spec_from_file_location("m167_run", M167 / "run.py")
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules["m167_run"] = module
    spec.loader.exec_module(module)
    return module


@dataclass(frozen=True)
class Ask:
    group: str
    names: tuple[str, ...]
    """The last public input first, which is Lean's count."""
    today: Point
    first: int
    to: int
    second: int
    lean: Callable[[Point], str]
    possible: Callable[[Point], bool]

    @property
    def given(self) -> Point:
        return (*self.today[: self.first], self.to, *self.today[self.first + 1 :])

    def at(self, n: int) -> bool:
        return self.possible((*self.given[: self.second], n, *self.given[self.second + 1 :]))

    @property
    def key(self) -> str:
        return f"{self.group} {self.names[self.first]}:={self.to} {self.names[self.second]}"

    def expected(self) -> tuple[str, str]:
        t = self.today[self.second]
        if self.at(t):
            return "enough", "enough"
        up = next((n for n in range(t + 1, t + FAR + 1) if self.at(n)), None)
        down = next((n for n in range(t - 1, -1, -1) if self.at(n)), None)
        return "never" if up is None else f"exactly {up}", "never" if down is None else f"exactly {down}"


def desk(names: tuple[str, ...], p: Point) -> str:
    """A desk with these numbers, by name."""
    v = dict(zip(names, p, strict=True))

    def hours(k: str) -> str:
        return "⟨" + ", ".join(str(v[f"{k}{who}{day}"]) for who in "abc" for day in ("Mon", "Tue", "Wed", "Thu")) + "⟩"

    head = ", ".join(f"{x} := {v[x]}" for x in ("needMon", "needTue", "needWed", "needThu", "ada", "ben", "cyn", "budget"))
    return f"({{ {head}, least := {hours('l')}, most := {hours('m')} }} : Desk).plan"


def box(p: Point) -> str:
    lid, size = p
    return f"(boxes.replyAny (Request.any (boxes.input {size} {lid})) runX)"


def box_possible(p: Point) -> bool:
    lid, size = p
    return lid <= 4 and any(6 * x + lid == size for x in (1, 2, 3))


def desks() -> list[Ask]:
    every = load().asks()
    out: list[Ask] = []
    for place in DESKS:
        a = every[place]
        possible = cache(a.possible)

        def spelled(p: Point, names: tuple[str, ...] = a.names) -> str:
            return desk(names, p)

        helps: list[Ask] = []
        others: list[Ask] = []
        for j, t in enumerate(a.today):
            for b in sorted({0, t - 2, t - 1, t + 1, t + 2, t + 4}):
                if b < 0 or b == t:
                    continue
                for i in range(len(a.today)):
                    if i != j:
                        q = Ask(f"desk {place}", a.names, a.today, j, b, i, spelled, possible)
                        (others if q.expected() == ("never", "never") else helps).append(q)
        out += helps + random.Random(f"{SEED} {place}").sample(others, UNHELPFUL)
    return out


def asks() -> list[Ask]:
    names = ("lid", "size")
    # A lid of 5 never fits, and no size of 5 has a result. So today there is none.
    sizes = [Ask("boxes, size", names, (5, size), 0, b, 1, box, box_possible) for size in range(21) for b in range(7) if b != 5]
    lids = [Ask("boxes, lid", names, (lid, 5), 1, b, 0, box, box_possible) for lid in range(7) for b in range(23) if b != 5]
    return desks() + sizes + lids


def command(i: int, a: Ask, rounds: int) -> str:
    return f'm172_ask "{i}" {rounds} {a.first} {a.to} {a.second} ({a.lean(a.today)}) ({a.lean(a.given)})\n'


def lean(out: Path, name: str, text: str) -> str:
    path = out / f"{name}.lean"
    path.write_text(text)
    r = subprocess.run(["lake", "env", "lean", "-Dbackward.match.sparseCases=false", str(path)], cwd=HERE, capture_output=True, text=True, check=False)
    if r.returncode:
        print(name, r.stdout[-2000:], r.stderr[-2000:], file=sys.stderr)
    return r.stdout


def record(path: Path, chosen: list[tuple[int, Ask]], said: str) -> None:
    replies = {int(r["key"]): r["reply"] for x in said.splitlines() if x.startswith("M172\t") for r in [json.loads(x.removeprefix("M172\t"))]}
    if missing := [a.key for i, a in chosen if i not in replies]:
        sys.exit(f"no line for {missing}")
    path.write_text("".join(json.dumps({"index": i, "key": a.key, **replies[i]}, ensure_ascii=False) + "\n" for i, a in chosen))
    print(f"{len(chosen)} questions")


def ask(out: Path) -> None:
    chosen = list(enumerate(asks()))
    files = {f"ask{part}": HEAD + "".join(command(i, a, 1) for i, a in chosen[part::JOBS]) for part in range(JOBS)}
    with ThreadPoolExecutor(JOBS) as pool:
        said = "".join(pool.map(lambda f: lean(out, *f), files.items()))
    record(out / "runs.jsonl", chosen, said)


def time(out: Path) -> None:
    """Of each desk, the first and the last helpful question and the first of the others, and seven boxes."""
    every = list(enumerate(asks()))
    chosen: list[tuple[int, Ask]] = []
    for g in dict.fromkeys(a.group for _, a in every):
        mine = [x for x in every if x[1].group == g]
        chosen += [mine[0], mine[len(mine) - UNHELPFUL - 1], mine[-UNHELPFUL]] if g.startswith("desk") else mine[::20]
    record(out / "times.jsonl", chosen, lean(out, "time", HEAD + "".join(command(i, a, 5) for i, a in chosen)))


def tables(path: Path, times: Path | None) -> None:
    every = asks()
    rows = [json.loads(x) for x in path.read_text().splitlines()]
    wrong: list[str] = []
    kinds: dict[str, Counter[str]] = {}
    for r in rows:
        a = every[r["index"]]
        assert a.key == r["key"]
        k = kinds.setdefault(a.group, Counter())
        got, right = (r["up"], r["less"]), a.expected()
        today = f"{a.key} (today {' '.join(map(str, a.today)) if a.group.startswith('boxes') else 'as recorded'})"
        if r["said"] != "no":
            wrong.append(f"{today}: today's request says {r['said']}")
        if got != right:
            wrong.append(f"{today}: {got}, not {right}")
        again = ("enough", "enough") if r["again"] == "yes" else (r["againUp"], r["againLess"])
        k["the same written again" if again == got else "another written again"] += 1
        if again != got:
            wrong.append(f"{today}: {got}, but written again {again}")
        t = a.today[a.second]
        near = [abs(int(w.split()[1]) - t) for w in got if w.startswith("exactly")]
        k["asked"] += 1
        k["enough" if got[0] == "enough" else "none" if not near else "one" if len(near) == 1 else "tie" if near[0] == near[1] else "two"] += 1
    print(f"{'group':12s} {'asked':>5s} | {'first is enough':>15s} {'one direction':>13s} {'both':>5s} {'both, as far':>12s} {'no number':>9s} | the same when written again")
    for g, k in kinds.items():
        print(f"{g:12s} {k['asked']:5d} | {k['enough']:15d} {k['one']:13d} {k['two']:5d} {k['tie']:12d} {k['none']:9d} | {k['the same written again']}")
    if times:
        print("\nms, median of five: the second change, and the request written again")
        for r in map(json.loads, times.read_text().splitlines()):
            print(f"  {r['key']:32s} {median(r['us']) / 1000:6.0f} {median(r['againUs']) / 1000:6.0f}")
    print(f"\nwrong: {len(wrong)}" + "".join(f"\n  {x}" for x in wrong))
    if wrong:
        sys.exit(1)


def main(args: list[str]) -> None:
    match args:
        case ["ask", out]:
            Path(out).mkdir(parents=True, exist_ok=True)
            ask(Path(out).resolve())
        case ["time", out]:
            Path(out).mkdir(parents=True, exist_ok=True)
            time(Path(out).resolve())
        case ["tables", path, *times]:
            tables(Path(path), Path(times[0]) if times else None)
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
