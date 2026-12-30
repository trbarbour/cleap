#!/usr/bin/env python3
"""Step M191: how much a table's evidence excludes where the query has a choice. PROTOCOL.md describes the rules.

    python3 scripts/m191/run.py ask DIR           # writes DIR/runs.jsonl and DIR/cycles.jsonl, one line for each request
    python3 scripts/m191/run.py time DIR          # writes DIR/times.jsonl, one process, five rounds
    python3 scripts/m191/run.py tables FILE [CYCLES TIMES]  # judges every line without Lean, and prints the report's tables

First build the clients that `Ways.lean` imports in the project, and `lake build` here.
"""

from __future__ import annotations

import importlib.util
import json
import os
import random
import re
import subprocess
import sys
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, replace
from functools import cache
from itertools import product
from pathlib import Path
from statistics import median
from typing import Any

HERE = Path(__file__).resolve().parent
JOBS = int(os.environ.get("JOBS", os.cpu_count() or 1))
SEED = 191
HEAD = "import Ways\nopen Cleap.Bridge.NegTable\n"
FAR = 16
"""Every unknown is tried from 0 to this. The inputs, the values and the constants of the queries are at most 9."""
TRIES = 200


def load(name: str) -> Any:
    """An earlier step's program: M177's requests, and M184's reader of printed cases."""
    spec = importlib.util.spec_from_file_location(f"{name}_run", HERE.parent / name / "run.py")
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[f"{name}_run"] = module
    spec.loader.exec_module(module)
    return module


M177 = load("m177")
M184 = load("m184")

Numbers = dict[str, int]


@dataclass(frozen=True)
class Way:
    guards: tuple[tuple[int, str], ...]
    """Each with its place in the query, from 1, as a Python expression. A name for a choice is replaced by what it is in this alternative."""
    result: str


@dataclass(frozen=True)
class Query:
    name: str
    public: tuple[str, ...]
    private: tuple[str, ...]
    ways: tuple[Way, ...]


def query(name: str, public: str, private: str, *ways: tuple[dict[int, str], str]) -> Query:
    return Query(f"Cleap.Bridge.{name}", tuple(public.split()), tuple(private.split()), tuple(Way(tuple(g.items()), r) for g, r in ways))


# Written by hand from the definitions, and not from what Lean says about them.
QUERIES = {q.name: q for q in (
    query("M8Client.sides", "p q", "a b", ({1: "p <= a", 2: "a <= q"}, "a"), ({3: "a <= b", 4: "b + 1 <= a"}, "b")),
    query("M8Client.readTwice", "lo", "a", ({1: "a <= lo", 2: "lo + 1 <= a"}, "a"), ({1: "a + 1 <= lo", 2: "lo + 1 <= a + 1"}, "a + 1")),
    query("M8Client.unreadSide", "p q", "a b", ({1: "p <= a", 2: "a <= q"}, "a"), ({3: "p <= b", 4: "b <= q"}, "a if b == 0 else b - 1")),
    query("M9Client.underOr", "k r", "a b c", ({1: "k <= b + c", 2: "b <= a", 3: "c <= a", 4: "a <= 9"}, "a"), ({}, "r")),
    query("M191Client.apart", "low high", "a", ({1: "a <= low"}, "a"), ({2: "high <= a"}, "a")),
    query("M191Client.empty", "low", "a b", ({1: "b <= a", 2: "a + 1 <= b"}, "a"), ({3: "a <= low"}, "a")),
    query("M191Client.before", "low", "a b", ({1: "low <= a", 2: "b + 2 <= a", 3: "3 <= b"}, "a"), ({1: "low <= a", 4: "a <= b"}, "b")),
    query("M191Client.three", "k", "a x y", ({1: "3 <= x + y", 2: "x <= a", 3: "y <= a"}, "a"), ({4: "4 <= a"}, "a"), ({}, "k")),
    query("M191Client.odd", "low", "a b", ({1: "a <= low"}, "a"), ({2: "2 * a == 2 * b + 1"}, "a")),
    query("M180Client.boxes", "size", "x", ({1: "1 <= x", 2: "6 * x == size", 3: "x <= 3"}, "x"), ({1: "1 <= x", 4: "10 * x == size", 5: "x <= 2"}, "x + x")),
    query("M180Client.ride", "people most", "v", ({1: "v <= most", 2: "people <= 7 * v", 3: "3 <= v"}, "v"), ({1: "v <= most", 4: "people <= 4 * v"}, "v + v")),
)}


@dataclass(frozen=True)
class Ask:
    group: str
    query: str
    inputs: tuple[int, ...]
    value: int | None

    @property
    def key(self) -> str:
        return f"{self.query.removeprefix('Cleap.Bridge.')} {' '.join(map(str, self.inputs))} = {'any' if self.value is None else self.value}"

    def lean(self) -> str:
        return str(M177.Ask(M177.Query(self.query, (), (), (), None), self.inputs, self.value).lean())


def before(form: str) -> list[Any]:
    """Step M184's requests with this kind of evidence."""
    every = M177.asks()
    return [every[r["index"]] for r in map(json.loads, (HERE.parent / "m184/runs.jsonl").read_text().splitlines()) if r["form"] == form]


def asks() -> list[Ask]:
    out = [Ask("M184", a.query.name, a.inputs, a.value) for a in before("alternatives")]
    for q in QUERIES.values():
        if q.name.split(".")[2] in ("M191Client", "M180Client"):
            every = list(product(range(9), repeat=len(q.public)))
            points = sorted(random.Random(f"{SEED} {q.name}").sample(every, min(9, len(every))))
            out += [Ask("new", q.name, p, v) for p in points for v in (*range(10), None)]
    return out


# ---- without Lean ----


@cache
def results(name: str, inputs: tuple[int, ...], w: int, shown: tuple[int, ...] | None) -> frozenset[int]:
    """The results of alternative `w` with only the guards of these numbers, by trying every number up to `FAR`."""
    q = QUERIES[name]
    way = q.ways[w]
    guards = [g for i, (_, g) in enumerate(way.guards) if shown is None or i in shown]
    test = compile(" and ".join(f"({g})" for g in guards) or "True", "guards", "eval")
    result = compile(way.result, "result", "eval")
    public = dict(zip(q.public, inputs, strict=True))
    return frozenset(eval(result, {}, v) for xs in product(range(FAR + 1), repeat=len(q.private)) for v in [public | dict(zip(q.private, xs, strict=True))] if eval(test, {}, v))


@dataclass(frozen=True)
class Part:
    scope: str
    numbers: tuple[int, ...]
    """Its guards' numbers in the alternative, from 1."""
    places: tuple[int, ...]
    guards: tuple[tuple[int, str], ...]
    cases: tuple[Any, ...]
    more: int


@dataclass(frozen=True)
class Said:
    scope: str
    value: int | None
    parts: tuple[Part, ...]


HEADS = M184.SCOPES
WAYS = ((r"no result", "every"), (r"none is (\d+) or less", "upTo"), (r"none is (\d+) or more", "from"), (r"none is (\d+)", "only"))


def read(text: str) -> Said:
    """Every line has to be understood."""
    lines = text.split("\n")
    scope, value = M184.scope_of(lines.pop(0).removeprefix("how much is excluded: "), HEADS)
    assert lines.pop() == "checked by the kernel on the query itself"
    parts: list[Part] = []
    values = {value} - {None}
    alls: set[int] = set()
    while lines:
        m = re.fullmatch(r"alternative (\d+) of (\d+): (.*?)(?:, by (guards? .*?)(?: \((guards? .*) of the query\))?:|, whatever its guards say)", lines.pop(0))
        assert m and int(m[1]) == len(parts) + 1
        alls.add(int(m[2]))
        s, v = M184.scope_of(m[3], WAYS)
        values |= {v} - {None}
        numbers = tuple(i + 1 for i in M184.places(m[4])) if m[4] else ()
        places = tuple(i + 1 for i in M184.places(m[5])) if m[5] else numbers
        guards: list[tuple[int, str]] = []
        while lines and (g := re.fullmatch(r"  guard (\d+): (.*)", lines[0])):
            guards.append((int(g[1]), g[2]))
            lines.pop(0)
        assert tuple(i for i, _ in guards) == numbers
        cases: list[Any] = []
        more = 0
        if lines and (c := re.fullmatch(r"  in (\d+) cases:", lines[0])):
            lines.pop(0)
            while lines and (x := re.fullmatch(r"    if (.*?): (.*?)(?:, by (guards? .*))?", lines[0])):
                t, w = M184.scope_of(x[2], M184.CASES)
                values |= {w} - {None}
                cases.append(M184.Case(tuple(M184.range_of(y) for y in x[1].split(" and ")), t, tuple(i + 1 for i in M184.places(x[3])) if x[3] else ()))
                lines.pop(0)
            if lines and (x := re.fullmatch(r"    and (\d+) more cases", lines[0])):
                more = int(x[1])
                lines.pop(0)
            assert len(cases) + more == int(c[1]) and (len(cases) == M184.SHOWN or not more)
        parts.append(Part(s, numbers, places, tuple(guards), tuple(cases), more))
    assert alls == {len(parts)} and len(values) <= 1
    return Said(scope, next(iter(values), None), tuple(parts))


def common(scopes: list[str]) -> str:
    """What several scopes have in common, from their meaning."""
    sides = {s for s in scopes if s != "every"}
    return "every" if not sides else sides.pop() if len(sides) == 1 else "only"


def judge(a: Ask, s: Said) -> list[str]:
    q = QUERIES[a.query]
    out: list[str] = []
    if s.value is not None and s.value != a.value:
        out.append(f"about {s.value}")
    if len(s.parts) != len(q.ways):
        return [*out, f"{len(s.parts)} alternatives"]
    if s.scope != common([p.scope for p in s.parts]):
        out.append(f"{s.scope} from {[p.scope for p in s.parts]}")
    public = dict(zip(q.public, a.inputs, strict=True))
    rng = random.Random(f"{SEED} {a.key}")
    for w, p in enumerate(s.parts):
        way = q.ways[w]
        if bad := sorted(r for r in results(a.query, a.inputs, w, None) if M184.excludes(s.scope, a.value, r)):
            out.append(f"the query: {s.scope}, but alternative {w + 1} has {bad[:3]}")
        if any(not 1 <= i <= len(way.guards) for i in p.numbers):
            out.append(f"alternative {w + 1} has no such guard")
            continue
        if tuple(way.guards[i - 1][0] for i in p.numbers) != p.places:
            out.append(f"alternative {w + 1}: places {p.places}")
        for keep in (None, tuple(i - 1 for i in p.numbers)):
            if bad := sorted(r for r in results(a.query, a.inputs, w, keep) if M184.excludes(p.scope, a.value, r)):
                out.append(f"alternative {w + 1}: {p.scope} by {keep}, but {bad[:3]}")
        faults: set[str] = set()
        for _ in range(TRIES):
            v = public | {x: rng.randint(0, 12) for x in q.private}
            for i, text in p.guards:
                if bool(eval(M184.python(text), {}, v)) != bool(eval(way.guards[i - 1][1], {}, v)):
                    faults.add(f"alternative {w + 1}: guard {i} isn't {text}")
            inside = [c for c in p.cases if c.has(v)]
            if p.cases and (len(inside) > 1 or not inside and not p.more):
                faults.add(f"alternative {w + 1}: {len(inside)} cases")
            for c in inside:
                if all(eval(way.guards[i - 1][1], {}, v) for i in c.guards) and M184.excludes(c.scope, a.value, eval(way.result, {}, v)):
                    faults.add(f"alternative {w + 1}: a case that isn't so")
        out += sorted(faults)
    return out


def spoiled(s: Said) -> list[tuple[str, Said]]:
    """Wrong explanations made from a right one."""
    out: list[tuple[str, Said]] = []
    if s.scope == "only":
        out += [("more than the alternatives have in common", replace(s, scope=x)) for x in ("upTo", "from", "every")]
    if s.scope in ("upTo", "from"):
        out.append(("more than the alternatives have in common", replace(s, scope="every")))
    if len(s.parts) > 1:
        out.append(("an alternative left out", replace(s, parts=s.parts[:-1])))
        if s.parts[0] != s.parts[1]:
            out.append(("two alternatives exchanged", replace(s, parts=(s.parts[1], s.parts[0], *s.parts[2:]))))
    for i, p in enumerate(s.parts):
        if p.places != p.numbers:
            out.append(("a number in the alternative taken for a place in the query", replace(s, parts=(*s.parts[:i], replace(p, places=p.numbers), *s.parts[i + 1:]))))
    return out


def widest(a: Ask) -> str:
    """The most that is true, by all results up to `FAR`."""
    rs = {r for w in range(len(QUERIES[a.query].ways)) for r in results(a.query, a.inputs, w, None)}
    return str(M177.widest(frozenset(rs), a.value)) if a.value is not None else "every"


# ---- Lean ----


def lean(out: Path, name: str, text: str) -> str:
    path = out / f"{name}.lean"
    path.write_text(text)
    r = subprocess.run(["lake", "env", "lean", "-Dbackward.match.sparseCases=false", str(path)], cwd=HERE, capture_output=True, text=True, check=False)
    (out / f"{name}.out").write_text(r.stdout)
    if r.returncode:
        print(name, r.stdout[-2000:], r.stderr[-2000:], file=sys.stderr)
    return r.stdout


def record(path: Path, chosen: list[tuple[int, Any]], said: str) -> None:
    replies = {int(r["key"]): r["reply"] for x in said.splitlines() if x.startswith("M191\t") for r in [json.loads(x.removeprefix("M191\t"))]}
    if missing := [a.key for i, a in chosen if i not in replies]:
        sys.exit(f"no line for {len(missing)} requests, first {missing[:3]}")
    path.write_text("".join(json.dumps({"index": i, "key": a.key, **replies[i]}, ensure_ascii=False) + "\n" for i, a in chosen))
    print(f"{path.name}: {len(chosen)} requests")


def ask(out: Path) -> None:
    for file, word, every in (("runs", "m191_ask", asks()), ("cycles", "m191_cycle", before("guardsCycle"))):
        chosen = list(enumerate(every))
        files = {f"{file}{part}": HEAD + "".join(f'{word} "{i}" {a.lean()}\n' for i, a in chosen[part::JOBS]) for part in range(JOBS)}
        with ThreadPoolExecutor(JOBS) as pool:
            record(out / f"{file}.jsonl", chosen, "".join(pool.map(lambda f: lean(out, *f), files.items())))


def time(out: Path) -> None:
    every = list(enumerate(asks()))
    chosen = [x for x in every if x[1].group == "M184"][::6] + [x for x in every if x[1].group == "new"][::25]
    record(out / "times.jsonl", chosen, lean(out, "time", HEAD + "".join(f'm191_time "{i}" 5 {a.lean()}\n' for i, a in chosen)))


def tables(path: Path, more: list[Path]) -> None:
    every = asks()
    rows = [json.loads(x) for x in path.read_text().splitlines()]
    assert len(rows) == len(every)
    wrong: list[str] = []
    counts: dict[str, Counter[str]] = {}
    scopes: Counter[tuple[str, str, str]] = Counter()
    kinds: dict[str, Counter[tuple[str, str]]] = {"M184": Counter(), "new": Counter()}
    made: Counter[str] = Counter()
    seen: Counter[str] = Counter()
    narrow: list[str] = []
    refused = 0
    for r in rows:
        a = every[r["index"]]
        assert a.key == r["key"]
        c = counts.setdefault(a.query.removeprefix("Cleap.Bridge."), Counter())
        c["asked"] += 1
        said: str = r["said"]
        if r["kinds"] == [] or r["kinds"][0].startswith("whole "):
            c["other"] += 1
            if a.group == "M184" or not said.startswith("how much is excluded isn't said here"):
                wrong.append(f"{a.key}: {said}")
            continue
        c["evidence"] += 1
        if not said.startswith("how much is excluded: "):
            c["unread"] += 1
            told = {int(m[1]): m[3] for x in said.split("\n")[1:] if (m := re.fullmatch(r"  alternative (\d+) \((.*?)\): (.*)", x))}
            if not told or said.split("\n")[0] != "how much is excluded isn't said, since not every alternative's evidence can be read:":
                wrong.append(f"{a.key}: {said}")
            for i, k in enumerate(r["kinds"]):
                kinds[a.group][k, told.get(i + 1, "read")] += 1
            continue
        c["explained"] += 1
        for k in r["kinds"]:
            kinds[a.group][k, "read"] += 1
        s = read(said)
        wrong += [f"{a.key}: {x}" for x in judge(a, s)]
        wide = widest(a)
        scopes[a.group, s.scope, wide] += 1
        c["narrower"] += s.scope != wide
        if s.scope != wide:
            narrow.append(f"{a.key}: {s.scope}, {wide} is true")
        for x in (r["missing"], r["twice"]):
            if x == "how much is excluded isn't said: there isn't one piece of evidence for each alternative":
                refused += 1
            else:
                wrong.append(f"{a.key}: a wrong number of pieces, and {x!r}")
        for what, x in spoiled(s):
            made[what] += 1
            seen[what] += bool(judge(a, x))
    print(f"{'query':24s} {'asked':>6s} {'no evidence for alternatives':>29s} {'evidence':>9s} {'explained':>10s} {'not read':>9s} {'narrower than true':>19s}")
    for name, c in counts.items():
        print(f"{name:24s} {c['asked']:6d} {c['other']:29d} {c['evidence']:9d} {c['explained']:10d} {c['unread']:9d} {c['narrower']:19d}")
    for group, name in (("M184", "step M184's 126 answers"), ("new", "the other queries")):
        print(f"\npieces of evidence, {name}")
        for (k, why), n in sorted(kinds[group].items()):
            print(f"  {n:4d} {k}: {why}")
    print("\nexcluded, and the most that is true")
    for (g, s1, s2), n in sorted(scopes.items()):
        print(f"  {n:4d} {g:5s} {s1:5s} {s2}")
    print("narrower than true:" + "".join(f"\n  {x}" for x in narrow[:12]) + (f"\n  and {len(narrow) - 12} more" if len(narrow) > 12 else ""))
    print(f"\na piece missing or one too many: refused {refused} of {2 * sum(c['explained'] for c in counts.values())}")
    print("control, wrong explanations and how many were noticed")
    for what, n in made.items():
        print(f"  {what}: {seen[what]} of {n}")
    if more:
        cycles = Counter(json.loads(x)["cycle"] for x in more[0].read_text().splitlines())
        print(f"\ncycles of queries without a choice (step M184's): {dict(sorted(cycles.items()))}")
        if cycles["refused"]:
            wrong.append("the kernel refused a sum")
    if more[1:]:
        times = [json.loads(x) for x in more[1].read_text().splitlines()]
        said_ = {r["index"]: r["said"].startswith("how much is excluded: ") for r in rows}
        print("\nms, median of five: middle, 95%, slowest")
        for ok, name in ((True, "explained"), (False, "only a reason")):
            mine = [r for r in times if said_[r["index"]] == ok]
            for word, field in (("reply", "plainUs"), ("explanation", "moreUs")):
                ys = sorted(median(r[field]) / 1000 for r in mine)
                print(f"  {name:14s} {len(mine):3d} {word:12s} {median(ys):6.0f} {ys[len(ys) * 95 // 100]:6.0f} {ys[-1]:6.0f}")
        late = sorted(((median(r["moreUs"]) / 1000, r["key"]) for r in times if median(r["moreUs"]) > 100_000), reverse=True)
        print(f"explanations over 100 ms: {len(late)}" + "".join(f"\n  {k}: {t:.0f}" for t, k in late))
    print(f"\nwrong: {len(wrong)}" + "".join(f"\n  {x}" for x in wrong[:20]))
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
        case ["tables", path, *more]:
            tables(Path(path), [Path(x) for x in more])
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
