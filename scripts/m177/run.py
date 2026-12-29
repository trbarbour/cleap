#!/usr/bin/env python3
"""Step M177: evidence of the tables as trees of splits, as PROTOCOL.md describes.

    python3 scripts/m177/run.py ask DIR           # writes DIR/runs.jsonl, one line for each request
    python3 scripts/m177/run.py time DIR          # writes DIR/times.jsonl, one process, five rounds
    python3 scripts/m177/run.py tables FILE [TIMES]  # judges every line without Lean, and prints the report's tables

First `lake build Cleap.Bridge.M177Client` and the other clients in the project, and `lake build` here.
"""

from __future__ import annotations

import json
import os
import random
import re
import subprocess
import sys
from collections import Counter
from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from functools import cache
from itertools import product
from pathlib import Path
from statistics import median, quantiles
from types import CodeType

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
JOBS = os.cpu_count() or 1
SEED = 177
CLIENTS = (177, 6, 7, 8, 9, 10, 11, 13, 15, 38)
CHOICES = 5
VALUES = range(10)
HEAD = "import Trees\nopen Cleap.Bridge.NegTable\n"


@dataclass(frozen=True)
class Query:
    name: str
    public: tuple[str, ...]
    private: tuple[str, ...]
    guards: tuple[str, ...]
    """As Python expressions."""
    result: str | None
    """`None` where the query isn't read here, such as one with a choice."""


def linear(text: str) -> str:
    return text.replace("≤", "<=").replace("=", "==").replace("<==", "<=").strip()


def queries() -> list[Query]:
    """Every query of the clients that has a table, read from its source."""
    out: list[Query] = []
    for step in CLIENTS:
        text = (ROOT / f"Cleap/Bridge/M{step}Client.lean").read_text()
        tables = set(re.findall(r"^#logic_neg_table (\w+)", text, re.M))
        public = {n: tuple(p.split()) for n, p in re.findall(r"^#logic_graph (\w+)(?: public ([\w ]+))?", text, re.M)}
        for name, body in re.findall(r"^@\[logic\] def (\w+) : N :=\n(.*?)(?=^#|^$)", text, re.M | re.S):
            if name not in tables:
                continue
            free = tuple(re.findall(r"let (\w+) : N := free", body))
            guards = tuple(linear(g) for g in re.findall(r"atom!\(([^()]*)\)", body))
            last = body.split("&>")[-1].strip().split("\n")[-1].strip()
            add = re.fullmatch(r"(N\.succ \()?Cleap\.Std\.add (\w+) (\w+)\)?", last)
            result = f"{add[2]} + {add[3]}" + (" + 1" if add[1] else "") if add else last if last in free else None
            if "<|>" in body or "match" in body:
                result = None
            out.append(Query(f"Cleap.Bridge.M{step}Client.{name}", public[name], tuple(x for x in free if x not in public[name]), guards, result))
    return out


@dataclass(frozen=True)
class Ask:
    query: Query
    inputs: tuple[int, ...]
    value: int | None

    @property
    def key(self) -> str:
        return f"{self.query.name.removeprefix('Cleap.Bridge.')} {' '.join(map(str, self.inputs))} = {'any' if self.value is None else self.value}"

    def lean(self) -> str:
        q = self.query.name
        inp = f"({' '.join([f'{q}.input', *map(str, self.inputs)])})"
        run = "⟨0, Cleap.Bridge.defaultSchedule, 2⟩"
        return f"{q}.replyAny (Request.any {inp}) {run}" if self.value is None else f"{q}.reply (Request.value {inp} (.ofNat {self.value})) {run}"


def asks() -> list[Ask]:
    out: list[Ask] = []
    for q in queries():
        every = list(product(range(7), repeat=len(q.public)))
        chosen = sorted(random.Random(f"{SEED} {q.name}").sample(every, min(CHOICES, len(every))))
        out += [Ask(q, p, v) for p in chosen for v in (*VALUES, None)]
    return out


@cache
def results(q: Query, inputs: tuple[int, ...], shown: tuple[int, ...] | None) -> frozenset[int]:
    """All results with small unknowns, of the query with only the guards at these places. A guard is tried as soon as its unknowns have numbers."""
    assert q.result is not None
    top = 12 if len(q.private) < 5 else 8
    names = [*q.public, *q.private]
    guards = [g for i, g in enumerate(q.guards) if shown is None or i in shown]

    def last(g: str) -> int:
        return max((names.index(x) for x in re.findall(r"[a-z]\w*", g)), default=0)

    by: list[CodeType] = [compile(" and ".join(f"({g})" for g in guards if max(last(g), len(q.public) - 1) == i) or "True", "guards", "eval") for i in range(len(names))]
    result = compile(q.result, "result", "eval")
    found: set[int] = set()
    v = dict(zip(q.public, inputs, strict=True))
    if q.public and not eval(by[len(q.public) - 1], {}, v):
        return frozenset()

    def go(i: int) -> None:
        if i == len(names):
            found.add(eval(result, {}, v))
            return
        for n in range(top + 1):
            v[names[i]] = n
            if eval(by[i], {}, v):
                go(i + 1)

    go(len(q.public))
    return frozenset(found)


def inside(scope: str, value: int | None) -> Callable[[int], bool]:
    def test(r: int) -> bool:
        if scope == "every" or value is None:
            return True
        return r <= value if scope == "upTo" else r >= value if scope == "from" else r == value

    return test


def widest(rs: frozenset[int], value: int | None) -> str:
    if not rs or value is None:
        return "every"
    return "upTo" if min(rs) > value else "from" if max(rs) < value else "only"


def lean(out: Path, name: str, text: str) -> str:
    path = out / f"{name}.lean"
    path.write_text(text)
    r = subprocess.run(["lake", "env", "lean", "-Dbackward.match.sparseCases=false", str(path)], cwd=HERE, capture_output=True, text=True, check=False)
    if r.returncode:
        print(name, r.stdout[-2000:], r.stderr[-2000:], file=sys.stderr)
    return r.stdout


def record(path: Path, chosen: list[tuple[int, Ask]], said: str) -> None:
    replies = {int(r["key"]): r["reply"] for x in said.splitlines() if x.startswith("M177\t") for r in [json.loads(x.removeprefix("M177\t"))]}
    if missing := [a.key for i, a in chosen if i not in replies]:
        sys.exit(f"no line for {missing}")
    path.write_text("".join(json.dumps({"index": i, "key": a.key, **replies[i]}, ensure_ascii=False) + "\n" for i, a in chosen))
    print(f"{len(chosen)} requests")


def command(i: int, a: Ask, rounds: int) -> str:
    return f'm177_ask "{i}" {rounds} {a.lean()}\n'


def ask(out: Path) -> None:
    chosen = list(enumerate(asks()))
    files = {f"ask{part}": HEAD + "".join(command(i, a, 1) for i, a in chosen[part::JOBS]) for part in range(JOBS)}
    with ThreadPoolExecutor(JOBS) as pool:
        said = "".join(pool.map(lambda f: lean(out, *f), files.items()))
    record(out / "runs.jsonl", chosen, said)


def time(out: Path) -> None:
    every = asks()
    rows = [json.loads(x) for x in (HERE / "runs.jsonl").read_text().splitlines()]
    chosen = [(r["index"], every[r["index"]]) for r in rows if r["scope"]][::10]
    record(out / "times.jsonl", chosen, lean(out, "time", HEAD + "".join(command(i, a, 5) for i, a in chosen)))


def tables(path: Path, times: Path | None) -> None:
    every = asks()
    rows = [json.loads(x) for x in path.read_text().splitlines()]
    wrong: list[str] = []
    forms: dict[str, Counter[str]] = {}
    whys: Counter[tuple[str, str]] = Counter()
    scopes: Counter[tuple[str, str]] = Counter()
    sizes: list[tuple[int, int, int, str]] = []
    narrow: list[str] = []
    for r in rows:
        a = every[r["index"]]
        assert a.key == r["key"]
        k = forms.setdefault(r["form"], Counter())
        k["asked"] += 1
        if not r["scope"]:
            whys[r["form"], r["why"]] += 1
            continue
        k["converted"] += 1
        q = a.query
        if q.result is None:
            wrong.append(f"{a.key}: converted, and not judged")
            continue
        test = inside(r["scope"], a.value)
        for shown in (None, tuple(r["shown"])):
            if bad := sorted(filter(test, results(q, a.inputs, shown))):
                wrong.append(f"{a.key}: {r['scope']} by {shown}, but {bad[:3]} are results")
        wide = widest(results(q, a.inputs, None), a.value)
        scopes[r["scope"], wide] += 1
        k["as wide as possible" if wide == r["scope"] else "narrower"] += 1
        if wide != r["scope"]:
            narrow.append(f"{a.key}: {r['scope']}, and {wide} is true")
        sizes.append((r["leaves"], r["depth"], r["nodes"], a.key))
    print(f"{len(rows)} requests, {len({a.query for a in every})} queries\n")
    print(f"{'evidence':26s} {'answers':>7s} {'converted':>9s} {'as wide as possible':>19s} {'narrower':>8s}")
    for f, k in sorted(forms.items()):
        print(f"{f:26s} {k['asked']:7d} {k['converted']:9d} {k['as wide as possible']:19d} {k['narrower']:8d}")
    print("\nnot converted")
    for (f, w), n in sorted(whys.items()):
        print(f"  {n:4d} {f}: {w}")
    print("\nexcluded by the tree, and in truth: " + ", ".join(f"{s}/{w} {n}" for (s, w), n in sorted(scopes.items())))
    print("narrower:" + "".join(f"\n  {x}" for x in narrow[:12]) + (f"\n  and {len(narrow) - 12} more" if len(narrow) > 12 else ""))
    leaves = sorted(x[0] for x in sizes)
    print(f"\nleaves: median {median(leaves):.0f}, most {max(sizes)[0]} ({max(sizes)[3]}); assumptions in a branch: at most {max(x[1] for x in sizes)}")
    if times:
        ms = {r["key"]: median(r["us"]) / 1000 for r in map(json.loads, times.read_text().splitlines())}
        print(f"\nms, median of five for each of {len(ms)}: middle {median(ms.values()):.0f}, 95% {quantiles(ms.values(), n=20)[-1]:.0f}, slowest " + ", ".join(f"{k} {v:.0f}" for k, v in sorted(ms.items(), key=lambda x: -x[1])[:3]))
        print("above 100 ms: " + str(sum(v > 100 for v in ms.values())))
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
