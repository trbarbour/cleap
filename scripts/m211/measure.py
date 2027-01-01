#!/usr/bin/env python3
"""Step M211: how an input has to change where names have unknowns of their own. PROTOCOL.md has the rules.

    python3 scripts/m211/measure.py ask DIR      # every request, as both commands answer it; JOBS processes, four unless it is set
    python3 scripts/m211/measure.py again DIR    # each number that a line recommends, and its nearer neighbour, asked directly
    python3 scripts/m211/measure.py time DIR     # a sample, one process, nothing else running, four rounds
    python3 scripts/m211/measure.py pack DIR     # the records, compressed, into data/
    python3 scripts/m211/measure.py tables DIR   # judges without Lean; DIR may be scripts/m211/data

First `lake build Cleap.Bridge.M211Repair`. The queries of step M202 and their truth are those of `scripts/m202/measure.py`."""

from __future__ import annotations

import importlib.util
import itertools
import json
import lzma
import os
import random
import re
import statistics
import subprocess
import sys
from collections import Counter
from collections.abc import Iterator
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from functools import cache
from pathlib import Path
from typing import Any, Literal

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
JOBS = int(os.environ.get("JOBS", "4"))
FAR = 25
"""The truth is known for inputs up to here. A number above it in a reply is an error of this program."""
Record = dict[str, Any]


def load(name: str, path: Path) -> Any:
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec and spec.loader
    module: Any = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


M202 = load("m202_measure", HERE.parent / "m202" / "measure.py")
Query, way, ask_, Y, ys, LOW, HIGH, UP, ADD, SUCC = M202.Query, M202.way, M202.ask, M202.Y, M202.ys, M202.LOW, M202.HIGH, M202.UP, M202.ADD, M202.SUCC

W = "(let z : N := free; atom!(need + 1 ≤ z) &> atom!(z ≤ 6) &> z)"
NEVER = "(let z : N := free; atom!(z + 1 ≤ z) &> z)"


def ws(n: int) -> set[int]:
    return {z for z in UP if n + 1 <= z <= 6}


def seven(n: int) -> set[int]:
    """`let b := free; let y := 7; b + 9 = need &> match b with 0 => y | w + 1 => w`."""
    return {7} if n == 9 else {n - 10} if n > 9 else set()


SOMETIMES = "let b : N := free; let y : N := (let z : N := free; atom!(z = 7) &> z); atom!(b + 9 = need) &> (match b with | .zero => y | .succ w => w)"
# The names of an alternative are given only where the reply gives them. `None` as in step M202: it stays unread.
AFTER = [
    Query(
        "after",
        "both",
        f"let y : N := {Y}; {ADD} y y <|> {SUCC} y",
        lambda n: {r for y in ys(n) for r in (2 * y, y + 1)},
        (way("z", LOW, HIGH, result=lambda v: 2 * v["z"]), way("z", LOW, HIGH, result=lambda v: v["z"] + 1)),
        ask_("1", "4", "5", "1:6", "1:5", "1:7"),
    ),
    Query(
        "after",
        "between",
        f"let y : N := {Y}; atom!(1 ≤ y) &> ({ADD} y y <|> y)",
        lambda n: {r for y in ys(n) if y for r in (2 * y, y)},
        (way("z", LOW, HIGH, lambda _, v: v["z"] >= 1, result=lambda v: 2 * v["z"]), way("z", LOW, HIGH, lambda _, v: v["z"] >= 1, result=lambda v: v["z"])),
        ask_("0", "4", "5", "0:0", "1:6", "1:5"),
    ),
    Query(
        "after",
        "one",
        f"let y : N := {Y}; {ADD} y y <|> (let x : N := free; atom!(x + 6 = need) &> x)",
        lambda n: {2 * y for y in ys(n)} | {x for x in UP if x + 6 == n},
        (way("z", LOW, HIGH, result=lambda v: 2 * v["z"]), way("x", lambda n, v: v["x"] + 6 == n, result=lambda v: v["x"])),
        ask_("4", "5", "6", "5:3", "9:3", "2:3"),
    ),
    Query(
        "after",
        "third",
        f"let y : N := {Y}; ({ADD} y y <|> y) <|> (let x : N := free; atom!(x + 3 = need) &> {ADD} x y)",
        lambda n: {r for y in ys(n) for r in (2 * y, y)} | {x + y for x in UP if x + 3 == n for y in ys(n)},
        (way("z", LOW, HIGH, result=lambda v: 2 * v["z"]), way("z", LOW, HIGH, result=lambda v: v["z"]), way("z x", LOW, HIGH, lambda n, v: v["x"] + 3 == n, result=lambda v: v["x"] + v["z"])),
        ask_("2", "5", "3:7", "4:5", "4:3", "4:6"),
    ),
    Query(
        "after",
        "halves",
        f"let y : N := ({Y} <|> (let z : N := free; atom!(z = need + 5) &> z)); {ADD} y y <|> y",
        lambda n: {r for y in ys(n) | {n + 5} for r in (2 * y, y)},
        tuple(way("z", *g, result=r) for g in ((LOW, HIGH), (lambda n, v: v["z"] == n + 5,)) for r in (lambda v: 2 * v["z"], lambda v: v["z"])),
        ask_("1", "5", "1:12", "1:6", "1:7", "5:8"),
    ),
    Query(
        "after",
        "uses",
        f"let y : N := {Y}; let w : N := (let z : N := free; atom!(z + 2 ≤ y) &> z); {ADD} w y <|> {ADD} y y",
        lambda n: {z + y for y in ys(n) for z in UP if z + 2 <= y} | {2 * y for y in ys(n)},
        (way("z z#2", LOW, HIGH, lambda _, v: v["z#2"] + 2 <= v["z"], result=lambda v: v["z#2"] + v["z"]), way("z", LOW, HIGH, result=lambda v: 2 * v["z"])),
        ask_("1", "4", "5", "1:6", "3:5", "3:4"),
    ),
    Query(
        "after",
        "drop",
        f"let y : N := {NEVER}; let b : N := free; atom!(need ≤ b) &> atom!(b ≤ 3) &> ({ADD} b y <|> b)",
        lambda n: set(range(n, 4)),
        (way("b z", lambda _, v: v["z"] + 1 <= v["z"], result=lambda v: v["b"] + v["z"]), way("b", lambda n, v: n <= v["b"], lambda _, v: v["b"] <= 3, result=lambda v: v["b"])),
        ask_("3", "4", "2:2", "2:1", "2:3", "0:4"),
    ),
    Query(
        "unread",
        "never",
        f"let y : N := {NEVER}; let b : N := free; atom!(need ≤ b) &> atom!(b ≤ 3) &> b",
        lambda n: set(range(n, 4)),
        (way("b", lambda n, v: n <= v["b"], lambda _, v: v["b"] <= 3, result=lambda v: v["b"]),),
        ask_("3", "4", "2:2", "2:1", "2:3", "0:4"),
    ),
    Query(
        "unread",
        "partner7",
        f"({SOMETIMES}) <|> (let y : N := {Y}; {ADD} y y)",
        lambda n: seven(n) | {2 * y for y in ys(n)},
        (None, way("z", LOW, HIGH, result=lambda v: 2 * v["z"])),
        ask_("2", "5", "2:6", "2:7", "9:7", "10:0"),
    ),
    Query("unread", "alone", SOMETIMES, seven, (None,), ask_("5", "9", "9:7", "10:0", "10:7")),
]
QUERIES = [*M202.QUERIES, *AFTER]
assert len({q.name for q in QUERIES}) == len(QUERIES)


@dataclass(frozen=True)
class Request:
    query: Any
    need: int
    value: int | None
    changing: bool

    @property
    def key(self) -> str:
        return f"{self.query.group} {self.query.name} {self.need} {'any' if self.value is None else self.value} {'change' if self.changing else 'plain'}"

    @property
    def lean(self) -> str:
        n, v = self.need, self.value
        term = f"replyAny (Request.any ({self.query.name}.input {n}))" if v is None else f"reply (Request.value ({self.query.name}.input {n}) (.ofNat {v}))"
        return f'm211_ask "{self.key}" {"need " if self.changing else ""}ROUNDS {self.query.name}.{term} ⟨0, defaultSchedule, 2⟩\n'


@cache
def results(name: str, group: str) -> tuple[frozenset[int], ...]:
    q = next(q for q in QUERIES if (q.group, q.name) == (group, name))
    return tuple(frozenset(q.results(n)) for n in range(FAR + 1))


def true(q: Any, need: int, value: int | None) -> bool:
    found = results(q.name, q.group)[need] if need <= FAR else q.results(need)
    return bool(found) if value is None else value in found


def values(q: Any) -> list[int | None]:
    """Any result, the smallest, the middle and the largest of all results at 0 to 12, and one that is none of them."""
    every = sorted(set().union(*results(q.name, q.group)[:13]))
    odd = next(k for k in itertools.count(1) if k not in every)
    return [None, *dict.fromkeys((every[0], every[len(every) // 2], every[-1], odd))] if every else [None, 1]


def requests() -> list[Request]:
    """Each query with `(changing := need)` at the inputs 0 to 8 that have no result, or not this one. And the plain requests of step M202, with those of the queries here."""
    change = [Request(q, n, v, True) for q in QUERIES for v in values(q) for n in range(9) if not true(q, n, v)]
    return change + [Request(q, n, v, False) for q in QUERIES for n, v in q.asked]


def run(out: Path, name: str, some: list[tuple[Request, str]], rounds: int) -> list[Record]:
    """Asks Lean. A request is declared with its query, before the first one about it."""
    text = (HERE / "Trial.lean").read_text() + "\nnamespace M211.Held\n"
    seen = set[str]()
    for r, line in some:
        if r.query.name not in seen:
            seen.add(r.query.name)
            text += r.query.lean
        text += line.replace("ROUNDS", str(rounds))
    path = out / f"{name}.lean"
    path.write_text(text + "\nend M211.Held\n")
    ran = subprocess.run(["lake", "env", "lean", "-Dbackward.match.sparseCases=false", str(path)], cwd=ROOT, capture_output=True, text=True, check=False)
    if ran.returncode:
        sys.exit(f"{path}: {(ran.stdout + ran.stderr)[-3000:]}")
    got = [json.loads(x.split("\t", 1)[1]) for x in ran.stdout.splitlines() if x.startswith("M211\t")]
    assert [x["key"] for x in got] == [r.key for r, _ in some], path
    return got


def shares(rs: list[Request]) -> list[list[Request]]:
    """Requests of one query stay together, about 40 in one file."""
    out: list[list[Request]] = [[]]
    for _, group in itertools.groupby(sorted(rs, key=lambda r: (r.query.group, r.query.name)), key=lambda r: (r.query.group, r.query.name)):
        if len(out[-1]) >= 40:
            out.append([])
        out[-1] += group
    return out


def many(out: Path, name: str, rs: list[Request]) -> None:
    parts = shares(rs)
    with ThreadPoolExecutor(JOBS) as pool:
        got = pool.map(lambda k: run(out, f"{name}{k:03}", [(r, r.lean) for r in parts[k]], 1), range(len(parts)))
        (out / f"{name}.jsonl").write_text("".join(json.dumps(x, ensure_ascii=False) + "\n" for xs in got for x in xs))


def records(out: Path, name: str) -> dict[str, Record]:
    plain = out / f"{name}.jsonl"
    text = plain.read_text() if plain.exists() else lzma.decompress((out / f"{name}.jsonl.xz").read_bytes()).decode()
    return {r["key"]: r for r in map(json.loads, text.splitlines())}


# What the line says, read as a person reads it


@dataclass(frozen=True)
class Side:
    """What is said of one direction."""

    kind: Literal["exact", "enough", "least", "open", "none"]
    enough: int | None = None
    way: int | None = None
    least: int | None = None


def short(line: str) -> str:
    """Without the reasons in brackets after an open number, which have semicolons and numbers of their own."""
    out, rest = "", line
    while m := re.search(r" is open [^(;]*\(", rest):
        depth, end = 1, m.end()
        while depth:
            depth += {"(": 1, ")": -1}.get(rest[end], 0)
            end += 1
        out, rest = out + rest[: m.end() - 2], rest[end:]
    return out + rest


def read(text: str, need: int, k: int) -> dict[str, Side] | str:
    """The line about `need`: one `Side` for `more` and `less`, or the words where it says nothing about a change."""
    line = next(x for x in text.splitlines() if x.startswith("need"))
    said = short(line.split(": ", 1)[1])
    if said.startswith(("how it has", "no change")):
        return said
    said = re.sub(r"^the fast search hasn't decided about \d+ itself; ", "", said)
    out = {"more": Side("none"), "less": Side("none")}
    if said.startswith("no number helps"):
        return out
    last = ""
    for part in said.split("; "):
        if m := re.fullmatch(r"(exactly )?(\d+) (more|less) is enough \((\d+)\)(?:, by alternative (\d+) of (\d+))?", part):
            last, n = m[3], int(m[4])
            assert abs(n - need) == int(m[2]) and (n > need) == (last == "more") and int(m[6] or 1) == k, line
            out[last] = Side("exact" if m[1] else "enough", n, int(m[5] or 1))
        elif m := re.match(r"at least (\d+) (more|less) is needed \((\d+)\), and whether (a smaller change|that) is enough is undecided, since ", part):
            assert abs(int(m[3]) - need) == int(m[1]), line
            old = out[m[2]]
            out[m[2]] = Side("enough", old.enough, old.way, int(m[3])) if m[4] == "a smaller change" else Side("least", least=int(m[3]))
        elif part.startswith("whether a smaller change is enough is undecided, since "):
            assert out[last].kind == "enough", line
        elif m := re.match(r"whether (more|less) helps is undecided, since ", part):
            out[m[1]] = Side("open")
        else:
            raise AssertionError(line)
    return out


def has(q: Any, w: int, need: int, value: int | None) -> bool:
    """Whether alternative `w` has a result there, from its own guards. One that step M202 leaves unread has none here."""
    a = q.ways[w - 1]
    return a is not None and any(
        all(g((need,), v) for g in a.guards) and value in (None, a.result((need,), v)) for xs in itertools.product(range(FAR + 16), repeat=len(a.names)) for v in [dict(zip(a.names, xs, strict=True))]
    )


def judge(r: Request, said: dict[str, Side]) -> list[str]:
    """Every fault of a line."""
    faults = []
    for name, side in said.items():
        every = range(r.need + 1, FAR + 1) if name == "more" else range(r.need - 1, -1, -1)
        good = next((n for n in every if true(r.query, n, r.value)), None)
        before = {"exact": side.enough, "least": side.least, "enough": side.least}.get(side.kind)
        nearer = good is not None and before is not None and (good < before if name == "more" else good > before)
        if nearer or (side.kind == "exact" and good != side.enough) or (side.kind == "none" and good is not None):
            faults.append(f"{name}: {side}, nearest {good}")
        if side.enough is not None:
            assert side.enough <= FAR and side.way
            if not true(r.query, side.enough, r.value):
                faults.append(f"{name}: {side.enough} has none")
            elif r.query.ways[side.way - 1] is not None and len(r.query.ways[side.way - 1].names) <= 2 and not has(r.query, side.way, side.enough, r.value):
                faults.append(f"{name}: not by alternative {side.way}")
    return faults


def spoken(text: str) -> str:
    """The plain reply: yes, no, or open."""
    said = M202.spoken(text)
    return str(said)


@cache
def by_request() -> dict[str, Request]:
    rs = requests()
    out = {r.key: r for r in rs}
    assert len(out) == len(rs)
    return out


def lines(asked: dict[str, Record], which: str) -> Iterator[tuple[Request, dict[str, Side] | str]]:
    every = by_request()
    for key, x in asked.items():
        r = every[key]
        if r.changing:
            yield r, read(x[which], r.need, len(r.query.ways))


def again(out: Path) -> None:
    """The numbers of `ask`'s lines, asked directly: the recommended one, and for an exact one the number before it."""
    todo: dict[str, Request] = {}
    for r, said in lines(records(out, "ask"), "now"):
        if isinstance(said, str):
            continue
        for name, side in said.items():
            if side.enough is not None:
                near = side.enough + (-1 if name == "more" else 1)
                for n in (side.enough, *((near,) if side.kind == "exact" else ())):
                    q = Request(r.query, n, r.value, False)
                    todo[q.key] = q
    many(out, "again", list(todo.values()))


def sample() -> list[Request]:
    """For the times: three changes and one plain request of each query, by lot."""
    lot = random.Random(211)
    out = []
    for q in QUERIES:
        mine = [r for r in requests() if r.query is q]
        for changing, n in ((True, 3), (False, 1)):
            some = [r for r in mine if r.changing == changing]
            out += lot.sample(some, min(n, len(some)))
    return out


def timed(out: Path) -> None:
    got = run(out, "time", [(r, r.lean) for r in sample()], 4)
    (out / "time.jsonl").write_text("".join(json.dumps(x, ensure_ascii=False) + "\n" for x in got))


def pack(out: Path) -> None:
    (HERE / "data").mkdir(exist_ok=True)
    for name in ("ask", "again", "time"):
        (HERE / "data" / f"{name}.jsonl.xz").write_bytes(lzma.compress((out / f"{name}.jsonl").read_bytes(), preset=9 | lzma.PRESET_EXTREME))


def state(said: dict[str, Side] | str) -> str:
    if isinstance(said, str):
        return "nothing said"
    kinds = {s.kind for s in said.values()}
    if kinds <= {"exact", "none"}:
        return "complete"
    return "open, with a number that is enough" if any(s.enough is not None for s in said.values()) else "open"


def tables(out: Path) -> None:
    asked, every, faults = records(out, "ask"), by_request(), list[str]()
    assert asked.keys() == every.keys()
    now = {r.key: s for r, s in lines(asked, "now")}
    old = {r.key: s for r, s in lines(asked, "before")}
    for key, said in now.items():
        r = every[key]
        # `requests` asks for a change only where there is none today.
        for which, s in (("before", old[key]), ("now", said)):
            if spoken(asked[key][which]) == "yes" or s == "no change is needed":
                faults.append(f"{key}: {which} says that it has one")
            elif not isinstance(s, str):
                faults += [f"{key}: {which}: {f}" for f in judge(r, s)]
        if state(old[key]) == "complete" and said != old[key]:
            faults.append(f"{key}: another complete line")
    print(f"## A changed input: {len(now)} requests about {len({every[k].query.name for k in now})} queries\n")
    print("set | requests | before: complete | open, a number | open | nothing | now: complete | open, a number | open | nothing")
    names = ("complete", "open, with a number that is enough", "open", "nothing said")
    for group in [*dict.fromkeys(q.group for q in QUERIES), "all", "any result", "one value"]:
        mine = [k for k in now if group in (every[k].query.group, "all", "any result" if every[k].value is None else "one value")]
        print(f"{group} | {len(mine)} | " + " | ".join(str(Counter(state(s[k]) for k in mine)[n]) for s in (old, now) for n in names))
    print(f"\nlines that are the same before and now: {sum(old[k] == now[k] for k in now)}; whole replies: {sum(asked[k]['before'] == asked[k]['now'] for k in now)}")
    print("complete, but nothing helps: " + str(sum(not isinstance(s, str) and all(x.kind == "none" for x in s.values()) for s in now.values())))
    silent = Counter(f"{every[k].query.group} {every[k].query.name}" for k in now if state(now[k]) == "nothing said")
    print(f"nothing said now: {dict(silent)}")
    # Fixed against any: a change for one value is never nearer than the nearest one for any result.
    pairs = 0
    for key, said in now.items():
        r = every[key]
        whole = now.get(Request(r.query, r.need, None, True).key)
        if r.value is None or isinstance(said, str) or whole is None or isinstance(whole, str):
            continue
        for name, side in said.items():
            other = whole[name]
            if side.enough is None or other.kind not in ("exact", "none"):
                continue
            pairs += 1
            if other.kind == "none" or abs(other.enough or 0) and (abs((other.enough or 0) - r.need) > abs(side.enough - r.need)):
                faults.append(f"{key}: {name}: nearer than for any result")
    print(f"\n## One value against any result: {pairs} pairs of directions with a number, never nearer unless it is in the faults")
    direct = records(out, "again")
    got: Counter[str] = Counter()
    for r, said in lines(asked, "now"):
        if isinstance(said, str):
            continue
        for name, side in said.items():
            if side.enough is None:
                continue
            here = spoken(direct[Request(r.query, side.enough, r.value, False).key]["now"])
            got[f"the number: {here}"] += 1
            if here != "yes":
                faults.append(f"{r.key}: asked again with {side.enough}: {here}")
            if side.kind == "exact":
                near = side.enough + (-1 if name == "more" else 1)
                y = spoken(direct[Request(r.query, near, r.value, False).key]["now"])
                got[f"the one before an exact number: {y}"] += 1
                if y == "yes":
                    faults.append(f"{r.key}: {near} has one too")
    print(f"\n## Asked again directly: {len(direct)} requests\n\n" + "\n".join(f"{k}: {n}" for k, n in sorted(got.items())))
    plain = [k for k in asked if not every[k].changing]
    print(f"\n## The plain reply: {len(plain)} requests, and the {len(direct)} above\n\nset | requests | true | answered: before | now | same text")
    moves: Counter[str] = Counter()
    for group in dict.fromkeys([q.group for q in QUERIES] + ["asked again"]):
        some = [(direct[k], k) for k in direct] if group == "asked again" else [(asked[k], k) for k in plain if every[k].query.group == group]
        right = 0
        done = [0, 0]
        for x, key in some:
            of, name, need, value, _ = key.split(" ")
            q = next(q for q in QUERIES if (q.group, q.name) == (of, name))
            t = "yes" if true(q, int(need), None if value == "any" else int(value)) else "no"
            right += t == "yes"
            a, b = spoken(x["before"]), spoken(x["now"])
            done = [done[0] + (a != "open"), done[1] + (b != "open")]
            moves[f"{a} to {b}"] += 1
            if a not in ("open", t) or b not in ("open", t) or (a != "open" and b == "open"):
                faults.append(f"{key}: truth {t}, before {a}, now {b}")
        print(f"{group} | {len(some)} | {right} | {done[0]} | {done[1]} | {sum(x['before'] == x['now'] for x, _ in some)}")
    print("; ".join(f"{k}: {n}" for k, n in sorted(moves.items())))
    print(f"\nFAULTS: {len(faults)}")
    for f in faults[:40]:
        print("  " + f)
    timings(out, every, old, now)


def timings(out: Path, every: dict[str, Request], old: dict[str, Any], now: dict[str, Any]) -> None:
    got = {k: [statistics.median(u) / 1000 for u in x["us"]] for k, x in records(out, "time").items()}
    print(f"\n## Times: {len(got)} requests, medians of four rounds, ms\n\nkind | requests | before: median, 90th, most | now: median, 90th, most | the most lost")
    kinds: dict[str, list[str]] = {}
    for k in got:
        kinds.setdefault(f"change: {state(old[k])} to {state(now[k])}" if every[k].changing else "plain", []).append(k)
    for kind, ks in sorted(kinds.items()):
        cols = [sorted(got[k][j] for k in ks) for j in (0, 1)]
        show = " | ".join(f"{statistics.median(c):.0f}, {c[(9 * len(c) - 1) // 10]:.0f}, {c[-1]:.0f}" for c in cols)
        worst = max(ks, key=lambda k: got[k][1] - got[k][0])
        print(f"{kind} | {len(ks)} | {show} | {got[worst][1] - got[worst][0]:.0f}, {worst}")
    slower = sorted(((b - a, k) for k, (a, b) in got.items() if b - a > 100), reverse=True)
    print(f"\nmore than 100 ms slower: {len(slower)}: " + "; ".join(f"{k} {d:.0f}" for d, k in slower))


def main(args: list[str]) -> None:
    match args:
        case [("ask" | "again" | "time" | "pack" | "tables") as what, directory]:
            out = Path(directory).resolve()
            out.mkdir(parents=True, exist_ok=True)
            {"ask": lambda d: many(d, "ask", requests()), "again": again, "time": timed, "pack": pack, "tables": tables}[what](out)
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
