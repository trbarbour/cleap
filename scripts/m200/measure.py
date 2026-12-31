#!/usr/bin/env python3
"""Step M200: once one input has a new number, how does another have to change, over all alternatives? PROTOCOL.md has the rules.

    python3 scripts/m200/measure.py ask DIR         # every question; JOBS processes, four unless it is set
    python3 scripts/m200/measure.py time DIR        # one process, three rounds
    python3 scripts/m200/measure.py pack DIR        # the records, compressed, into data/
    python3 scripts/m200/measure.py tables DIR      # judges without Lean; DIR may be scripts/m200/data

First `lake build` here. A file that is finished isn't asked again."""

from __future__ import annotations

import importlib.util
import json
import lzma
import os
import random
import statistics
import subprocess
import sys
from collections import Counter, defaultdict
from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from functools import cache
from itertools import product
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
JOBS = int(os.environ.get("JOBS", "4"))
SEED = 200
FAR = 160
SIZE = 48
HEAD = "import Trial\nopen Cleap.Std\nopen Cleap.Bridge Cleap.Bridge.NegTable\nset_option maxRecDepth 100000\n"
CLIENT = "Cleap.Bridge.M200Client."
Record = dict[str, Any]
Point = tuple[int, ...]
Ways = Callable[[Point], frozenset[int]]


def step(name: str, file: str) -> Any:
    path = HERE.parent / name / f"{file}.py"
    sys.path.insert(0, str(path.parent))
    spec = importlib.util.spec_from_file_location(f"{name}_{file}", path)
    assert spec and spec.loader
    module: Any = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    sys.path.pop(0)
    return module


M180, M183 = step("m180", "run"), step("m183", "run")


@dataclass(frozen=True)
class Question:
    """Points and places in the public order."""

    group: str
    query: str
    declared: str
    names: tuple[str, ...]
    today: Point
    first: int
    to: int
    second: int
    ways: Ways
    far: int = FAR

    @property
    def key(self) -> str:
        return f"{self.group} {self.query.split('.')[-1]} {' '.join(map(str, self.today))}, {self.names[self.first]} = {self.to}, {self.names[self.second]}"

    def lean(self, p: Point) -> str:
        return f"({self.query}.replyAny (Request.any ({self.query}.input {' '.join(map(str, p))})) Cleap.Bridge.M180Client.run)"

    @property
    def given(self) -> Point:
        return put(self.today, self.first, self.to)

    def command(self, mode: str) -> str:
        last = len(self.names) - 1
        return f'm200 "{self.key}" {mode} {last - self.first} {self.to} {last - self.second} {self.lean(self.today)} {self.lean(self.given)}\n'


def put(p: Point, i: int, n: int) -> Point:
    return (*p[:i], n, *p[i + 1 :])


def parcel(p: Point) -> frozenset[int]:
    size, weight = p
    return M180.chosen(size >= 3 and 3 * size <= weight, size >= 5 and 2 * size + 1 <= weight)


def crates(p: Point) -> frozenset[int]:
    size, lid = p
    return M180.chosen(*(any(k * x + lid == size for x in (1, 2)) for k in (6, 10)))


def unread(p: Point) -> frozenset[int]:
    need, most = p
    return M180.chosen(need <= most, need + 4 <= most)


@cache
def equation() -> bool:
    return any((3489 - 307 * a - 918 * b - 1684 * c - 690 * d) % 865 == 0 and 307 * a + 918 * b + 1684 * c + 690 * d <= 3489 for a in range(12) for b in range(4) for c in range(3) for d in range(6))


def hard(p: Point) -> frozenset[int]:
    need, cap = p
    return M180.chosen(need <= 5 and cap >= 2 and equation(), need <= 3)


def questions() -> list[Question]:
    out: list[Question] = []

    def put_(group: str, query: str, names: tuple[str, ...], points: list[Point], ways: Ways, count: int, declared: str = "") -> None:
        dice = random.Random(f"{SEED} {query}")
        ways = cache(ways)
        for p in points:
            for j, i in product(range(len(names)), repeat=2):
                if i != j:
                    for b in sorted(dice.sample([b for b in range(13) if b != p[j]], count)):
                        out.append(Question(group, query, declared, names, p, j, b, i, ways))

    old: dict[str, list[Any]] = defaultdict(list)
    for a in M180.asks():
        if a.group in ("ride", "pairUp", "random", "steps"):
            assert a.settled
            old[a.key.split()[0]].append(a)
    for name, some in old.items():
        a = some[0]
        put_(a.group, f"Cleap.Bridge.M180Client.{name}" if a.group in ("ride", "pairUp") else name, a.names, [x.today for x in some if not x.ways(x.today)], a.ways, 2, a.declared)
    dice = random.Random(SEED)
    for name, names, ways, space, n in (("parcel", ("size", "weight"), parcel, product(range(9), range(0, 22, 3)), 30), ("crates", ("size", "lid"), crates, product(range(2, 14), range(5)), 24)):
        points = [p for p in space if not ways(p)]
        put_(name, CLIENT + name, names, sorted(dice.sample(points, n)), ways, 2)
    put_("hard", CLIENT + "hard", ("need", "cap"), [(8, 1), (9, 4), (12, 1)], hard, 3)
    put_("unread", CLIENT + "unread", ("need", "most"), [(9, 2), (12, 5), (5, 0)], unread, 3)
    single = [a for a in M183.asks() if a.form in ("", "shared") and a.group in ("twice", "cancels", "seesaw", "shift", "crates", "desk")]
    for a in single[::2]:
        # Step M183 has its points from the last input on.
        last, name = len(a.names) - 1, a.lean(a.today).removeprefix("(").split(".replyAny")[0]
        out.append(Question("single", name, "", a.names[::-1], a.today[::-1], last - a.first, a.to, last - a.second, lambda p, a=a: frozenset({0}) if a.possible(p[::-1]) else frozenset(), a.far))
    keys = Counter(q.key for q in out)
    assert max(keys.values()) == 1, keys.most_common(3)
    return out


# The runs


def lean(out: Path, name: str, some: list[Question], mode: str) -> list[Record]:
    path = out / f"{name}.lean"
    done = path.with_suffix(".done")
    if done.exists():
        return [json.loads(x) for x in done.read_text().splitlines()]
    text, seen = HEAD, set[str]()
    for q in some:
        text += ("" if q.declared in seen else q.declared) + q.command(mode)
        seen.add(q.declared)
    path.write_text(text)
    ran = subprocess.run(["lake", "env", "lean", "-Dbackward.match.sparseCases=false", str(path)], cwd=HERE, capture_output=True, text=True, check=False)
    path.with_suffix(".log").write_text(ran.stdout + ran.stderr)
    got = [json.loads(x.removeprefix("M200\t")) for x in ran.stdout.splitlines() if x.startswith("M200\t")]
    if ran.returncode or [r["key"] for r in got] != [q.key for q in some]:
        sys.exit(f"{path}: {(ran.stdout + ran.stderr)[-3000:]}")
    done.write_text("".join(json.dumps(r, ensure_ascii=False) + "\n" for r in got))
    return got


def ask(out: Path) -> None:
    parts: list[list[Question]] = []
    for q in questions():
        if not parts or (len(parts[-1]) >= SIZE and q.query != parts[-1][-1].query) or len(parts[-1]) >= 2 * SIZE:
            parts.append([])
        parts[-1].append(q)
    with ThreadPoolExecutor(JOBS) as pool:
        got = list(pool.map(lambda k: lean(out, f"ask{k:02}", parts[k], "check"), range(len(parts))))
    (out / "asked.jsonl").write_text("".join(json.dumps(r, ensure_ascii=False) + "\n" for rs in got for r in rs))
    print(f"{sum(map(len, got))} questions")


def timed(out: Path) -> None:
    every = questions()
    some = [q for q in every if q.group in ("ride", "pairUp", "parcel")] + [q for q in every if q.group == "random"][::8]
    for k in range(3):
        got = lean(out, f"time{k}", some, "time")
        (out / f"time-{k}.jsonl").write_text("".join(json.dumps(r, ensure_ascii=False) + "\n" for r in got))


def pack(out: Path) -> None:
    (HERE / "data").mkdir(exist_ok=True)
    for name in ("asked", "time-0", "time-1", "time-2"):
        (HERE / "data" / f"{name}.jsonl.xz").write_bytes(lzma.compress((out / f"{name}.jsonl").read_bytes(), preset=9 | lzma.PRESET_EXTREME))


def records(directory: Path, name: str) -> list[Record]:
    plain = directory / f"{name}.jsonl"
    text = plain.read_text() if plain.exists() else lzma.decompress((directory / f"{name}.jsonl.xz").read_bytes()).decode()
    return [json.loads(x) for x in text.splitlines()]


# Judging, without Lean


def nearest(q: Question, base: Point, place: int, up: bool) -> tuple[int, frozenset[int]] | None:
    """The nearest other number of this input with a result, and the alternatives that have one there."""
    t = base[place]
    return next(((n, w) for n in (range(t + 1, q.far + 1) if up else range(t - 1, -1, -1)) if (w := q.ways(put(base, place, n)))), None)


def direction(q: Question, base: Point, place: int, up: bool, x: Record) -> list[str]:
    """What is wrong with one direction."""
    right, t = nearest(q, base, place, up), base[place]

    def before(n: int) -> bool:
        return right is None or (n <= right[0] if up else right[0] <= n)

    match x["kind"]:
        case "exactly":
            return [] if right is not None and x["n"] == right[0] and x["way"] == min(right[1]) else [f"exactly {x['n']} by {x['way']}, not {right}"]
        case "enough":
            good = x["way"] in q.ways(put(base, place, x["n"])) and (x["n"] > t) == up and (x["least"] is None or before(x["least"])) and x["open_"]
            return [] if good else [f"{x}, not {right}"]
        case "atLeast":
            return [] if before(x["least"]) and x["open_"] else [f"{x}, not {right}"]
        case "never":
            return [] if right is None else [f"never, not {right}"]
        case "undecided":
            return [] if x["open_"] else [f"{x}"]
        case k:
            return [k]


def judged(q: Question, base: Point, place: int, said: Any) -> list[str]:
    here = q.ways(base)
    if said == "unread":
        return ["unread"]
    if "enough" in said:
        return [] if said["enough"][0] in here else [f"enough by {said['enough']}, not {here}"]
    bad = [f"{here} has a result without a change"] if here and not said["unread"] and "undecided" not in (said["up"]["kind"], said["less"]["kind"]) else []
    return bad + [f"{d}: {b}" for d in ("up", "less") for b in direction(q, base, place, d == "up", said[d])]


def tables(out: Path) -> None:
    qs = {q.key: q for q in questions()}
    got = records(out, "asked")
    assert [r["key"] for r in got] == list(qs)
    wrong: list[str] = []
    kinds: dict[str, Counter[str]] = defaultdict(Counter)
    sums: dict[tuple[str, Point, int, int], list[tuple[int, int, int]]] = defaultdict(list)
    made = noticed = 0
    for r in got:
        q = qs[r["key"]]
        n = kinds[q.group]
        n["questions"] += 1
        said, line = r["said"], r["line"]
        base = q.given
        assert r["names"] == [q.names[q.first], q.names[q.second]]
        if (r["today"] == "no") == bool(q.ways(q.today)) and q.group != "unread":
            wrong.append(f"{q.key}: today {r['today']}")
        wrong += [f"{q.key}: {b}" for b in judged(q, base, q.second, said)]
        if said == "unread":
            continue
        prefix = f"with {q.names[q.first]} = {q.to}: "
        reply, text = r["again"]
        again = text.splitlines()[-2] if reply == "no" else ""
        if "enough" in said:
            n["the first is enough"] += 1
            if q.group != "unread" and (reply != "yes" or f"{q.names[q.second]}: no change is needed" not in text):
                wrong.append(f"{q.key}: written again {reply}")
        else:
            for d in ("up", "less"):
                n[said[d]["kind"]] += 1
                x = said[d]
                if x["kind"] == "exactly":
                    right = nearest(q, base, q.second, d == "up")
                    n["ties between alternatives"] += right is not None and len(right[1]) > 1
                    for y in [{**x, "n": x["n"] + 1}, {**x, "n": x["n"] - 1}, {**x, "kind": "never"}, *({**x, "way": w} for w in range(said["ways"]) if right is not None and w not in right[1])]:
                        made += 1
                        noticed += bool(direction(q, base, q.second, d == "up", y))
            n["both directions equally far"] += line.endswith(". Both are equally far")
            if q.group != "unread":
                same = line.removesuffix(". Both are equally far") == prefix + again
                n["the same line written again"] += same
                if not same:
                    wrong.append(f"{q.key}: {line}\n    written again ({reply}): {again or text[:300]}")
        if q.group == "single" and r["m183"] != line:
            wrong.append(f"{q.key}: {line}\n    M183: {r['m183']}")
        for b in r["back"]:
            n["asked the other way round"] += 1
            turned = put(q.today, q.second, b["at"])
            wrong += [f"{q.key}, back from {b['at']}: {x}" for x in judged(q, turned, q.first, b["said"])]
            up = q.to > q.today[q.first]
            if "enough" in b["said"]:
                n["back: the second change alone is enough"] += 1
            else:
                x = b["said"]["up" if up else "less"]
                if x["kind"] == "exactly":
                    n["back: the same number" if x["n"] == q.to else "back: a nearer number"] += 1
                    if (x["n"] > q.to) == up and x["n"] != q.to:
                        wrong.append(f"{q.key}, back from {b['at']}: {x['n']} is further than {q.to}")
                elif q.group not in ("hard", "unread"):
                    wrong.append(f"{q.key}, back from {b['at']}: {x}")
        if "enough" not in said:
            for d in ("up", "less"):
                if said[d]["kind"] == "exactly":
                    sums[q.query, q.today, q.first, q.second].append((q.to, said[d]["n"], d == "up"))
    more = []
    for (query, today, first, second), xs in sums.items():
        for b, m, up in xs:
            for c, k, up2 in xs:
                t = today[first]
                if up == up2 and (b - t) * (c - t) > 0 and abs(c - t) > abs(b - t) and abs(k - today[second]) > abs(m - today[second]):
                    more.append(f"{query.split('.')[-1]} {today}: input {first} to {b} needs {m}, to {c} needs {k}")
    print(f"## {len(got)} questions\n")
    for g, c in kinds.items():
        print(f"{g}: " + ", ".join(f"{k} {v}" for k, v in c.items()))
    print(f"\nall: " + ", ".join(f"{k} {v}" for k, v in sum(kinds.values(), Counter[str]()).items()))
    print(f"\na larger first change that needs a larger second one: {len(more)}, such as {more[:4]}")
    print(f"wrong answers made from right ones: {made}, noticed {noticed}\nwrong: {len(wrong)}" + "".join(f"\n  {x}" for x in wrong[:25]))
    if list(out.glob("time-*")):
        times(out)
    if wrong or made != noticed:
        sys.exit("STOP")


def times(out: Path) -> None:
    us: dict[str, list[list[int]]] = defaultdict(list)
    for k in range(3):
        for r in records(out, f"time-{k}"):
            us[r["key"]].append(r["us"])
    ms = {k: [statistics.median(x[i] for x in xs) / 1000 for i in (0, 1)] for k, xs in us.items()}
    print("\n## Times, medians of three, ms: this line, and the installed reply to the request written again\n")
    for g in dict.fromkeys(k.split()[0] for k in ms):
        xs = [v for k, v in ms.items() if k.split()[0] == g]
        print(f"{g}: {len(xs)} questions, middle {statistics.median(a for a, _ in xs):.0f} and {statistics.median(b for _, b in xs):.0f}, most {max(a for a, _ in xs):.0f} and {max(b for _, b in xs):.0f}")
    print("over 1 second: " + (", ".join(f"{k} {a:.0f}" for k, (a, _) in ms.items() if a > 1000) or "none"))


def main(args: list[str]) -> None:
    kinds: dict[str, Callable[[Path], None]] = {"ask": ask, "time": timed, "pack": pack, "tables": tables}
    match args:
        case [kind, d] if kind in kinds:
            Path(d).mkdir(parents=True, exist_ok=True)
            kinds[kind](Path(d).resolve())
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
