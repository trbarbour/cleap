#!/usr/bin/env python3
"""Step M163: named sums read in bounded work. PROTOCOL.md has the rules.

    python3 scripts/m163/measure.py typed DIR         # what is answered in each way, as data; two processes
    python3 scripts/m163/measure.py judge DIR         # evidence put to other requests, and changed evidence; two processes
    python3 scripts/m163/measure.py doubling DIR      # sums doubled again and again, one process
    python3 scripts/m163/measure.py time DIR REPEAT   # the commands timed, one process; REPEAT is 0, 1, …
    python3 scripts/m163/measure.py pack DIR          # every record, compressed, into data/
    python3 scripts/m163/measure.py tables DIR        # the tables of the report; DIR may be scripts/m163/data

First `lake build` here. `typed` comes first, since the others read its file. The runs' files, step M154's queries and the replay of a derivation are step M154's (`scripts/m154/measure.py`)."""

from __future__ import annotations

import importlib.util
import itertools
import lzma
import re
import statistics
import sys
from collections import Counter, defaultdict
from collections.abc import Callable, Iterable
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from math import ceil
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent


def step_m154() -> Any:
    path = HERE.parent / "m154" / "measure.py"
    spec = importlib.util.spec_from_file_location("m154_measure", path)
    assert spec and spec.loader
    module: Any = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    module.HERE = HERE  # its runs then use this directory's build
    return module


M154 = step_m154()
WAYS = {"find": "#logic_neg_find", "any": "#m154_find", "plan": "#m163_find", "find again": "#logic_neg_find"}
JOBS = 2
UP = 5
Numbers = tuple[int, ...]
Named = dict[str, int]
"""The private numbers under their displayed names."""


@dataclass(frozen=True)
class Query:
    """A query in Python, as functions of the names. `names` is the order in which the query binds its unknowns."""

    names: tuple[str, ...]
    guards: tuple[Callable[[Numbers, Named], bool], ...]
    result: Callable[[Numbers, Named], int]


# Step M154's queries once more, now with their names. `agree` compares them with step M154's own conditions.
OLD = {
    "trio": Query(
        ("a", "b", "c"),
        (lambda i, v: i[0] <= v["a"], lambda _, v: v["a"] <= v["b"], lambda _, v: v["b"] <= v["c"], lambda i, v: v["c"] <= i[1]),
        lambda _, v: v["a"] + v["b"] + v["c"],
    ),
    "packs": Query(("a", "b", "c"), (lambda i, v: 6 * v["a"] + 10 * v["b"] + 15 * v["c"] == i[0], lambda i, v: v["a"] + v["b"] + v["c"] <= i[1]), lambda _, v: v["a"] + v["b"] + v["c"]),
    "week": Query(
        ("aMon", "aTue", "bMon", "bTue"),
        (
            lambda i, v: v["aMon"] <= i[2],
            lambda i, v: v["aTue"] <= i[2],
            lambda i, v: v["bMon"] <= i[2],
            lambda i, v: v["bTue"] <= i[2],
            lambda i, v: i[0] <= 3 * (v["aMon"] + v["aTue"]) + 2 * (v["bMon"] + v["bTue"]),
            lambda i, v: 7 * (v["aMon"] + v["aTue"]) + 5 * (v["bMon"] + v["bTue"]) <= i[1],
        ),
        lambda _, v: v["aMon"] + v["aTue"] + v["bMon"] + v["bTue"],
    ),
    "steps": Query(("a", "b"), (lambda i, v: i[0] <= 2 * v["a"], lambda i, v: 5 * v["a"] + v["b"] <= i[1], lambda _, v: 1 <= v["b"]), lambda _, v: 4 * v["a"] + 2 * v["b"] + 1),
    "evens": Query(("a", "b"), (lambda i, v: 2 * v["a"] == 2 * v["b"] + i[0],), lambda _, v: 2 * v["a"] + 2 * v["b"]),
    "boxes": Query(
        ("t", "b", "a"),
        (lambda i, v: i[0] <= v["t"], lambda i, v: 2000 * (v["a"] + v["b"]) + i[1] <= 2000 * v["t"], lambda _, v: 2000 * v["t"] <= 2000 * (v["a"] + v["b"]) + 1999),
        lambda _, v: v["a"] + v["b"],
    ),
}
NEW = {
    "tiers": Query(("c", "b", "a"), (lambda i, v: v["c"] + 2 * v["b"] <= i[0], lambda i, v: i[1] <= v["b"], lambda _, v: 2 * v["a"] + 1 == v["c"]), lambda _, v: v["c"] + 2 * v["b"] + v["a"]),
    "shades": Query(
        ("x", "x#2", "x#3"),
        (lambda i, v: i[0] <= 2 * v["x"], lambda _, v: 1 <= v["x#2"], lambda i, v: 4 * v["x"] + v["x#2"] <= i[1], lambda _, v: 3 * v["x#3"] == 2 * v["x#2"]),
        lambda _, v: 4 * v["x"] + v["x#2"] + v["x#3"],
    ),
    "turns": Query(("b", "a"), (lambda i, v: i[0] <= 4 * v["b"], lambda i, v: 4 * v["b"] + v["a"] <= i[1], lambda _, v: v["b"] <= 2 * v["a"]), lambda _, v: 4 * v["b"] + 2 * v["a"]),
    "quoted": Query(
        ("b", "b#2", "«b#2»"),
        (lambda i, v: i[0] <= 2 * v["b"], lambda _, v: v["b#2"] == 2 * v["b"] + 1, lambda _, v: v["«b#2»"] == v["b#2"] + 3, lambda i, v: 2 * v["b"] + v["b#2"] + v["«b#2»"] <= i[1]),
        lambda _, v: 2 * v["b"] + v["b#2"] + v["«b#2»"],
    ),
    "spare": Query(("a", "_u", "v"), (lambda i, v: i[0] <= v["a"] + v["v"], lambda _, v: v["v"] + 2 <= v["a"], lambda i, v: v["a"] <= i[1]), lambda _, v: v["a"] + 2 * v["v"]),
    "crates": Query(
        ("t", "a", "b", "c"),
        (
            lambda i, v: i[0] <= v["t"],
            lambda i, v: 1200 * (v["a"] + v["b"] + v["c"]) + i[1] <= 1200 * v["t"],
            lambda _, v: 1200 * v["t"] <= 1200 * (v["a"] + v["b"] + v["c"]) + 1199,
        ),
        lambda _, v: v["a"] + v["b"] + v["c"],
    ),
    "trays": Query(
        ("t", "a", "b"),
        (lambda i, v: i[0] <= v["t"], lambda i, v: 3000 * (2 * v["a"] + v["b"]) + i[1] <= 3000 * v["t"], lambda _, v: 3000 * v["t"] <= 3000 * (2 * v["a"] + v["b"]) + 2999),
        lambda _, v: 2 * v["a"] + v["b"],
    ),
}
QUERIES = OLD | NEW
# The inputs that are asked, and whether there is a result.
ASKED: dict[str, tuple[str, dict[Numbers, bool]]] = {
    "tiers": ("names", {(10, 2): True, (5, 2): True, (4, 2): False, (1, 0): True, (0, 0): False}),
    "shades": ("names", {(3, 11): True, (3, 10): False, (0, 3): True, (0, 2): False, (10, 100): True}),
    "turns": ("names", {(5, 9): True, (5, 8): False, (0, 0): True, (40, 45): True, (40, 44): False}),
    "quoted": ("names", {(3, 17): True, (3, 16): False, (0, 5): True, (0, 4): False}),
    "spare": ("names", {(5, 4): True, (7, 4): False, (0, 1): False, (0, 2): True}),
    "boxes": ("misses", {(5, 2): False, (5, 7): False, (50, 3): False, (0, 1): False}),
    "crates": ("misses", {(5, 0): True, (5, 1): False, (9, 4): False}),
    "trays": ("misses", {(5, 0): True, (5, 1): False, (12, 7): False}),
}


def satisfied(q: Query, i: Numbers, v: Named) -> bool:
    return all(g(i, v) for g in q.guards)


def small(q: Query, most: int = UP) -> list[Named]:
    return [dict(zip(q.names, x, strict=True)) for x in itertools.product(range(most + 1), repeat=len(q.names))]


def positional(name: str) -> None:
    """Step M154's harness judges evidence with conditions on positions. They are made from the names here."""
    q = QUERIES[name]
    kind, asked = ASKED[name]
    M154.QUERIES[name] = M154.Query(kind, len(q.names), lambda i, x: satisfied(q, i, dict(zip(q.names, x, strict=True))), lambda i, x: q.result(i, dict(zip(q.names, x, strict=True))), asked)


# Two statements of step M154's queries agree; the answers in `ASKED` agree with all small numbers, with no unknown above 12.
for _name, _q in OLD.items():
    _old = M154.QUERIES[_name]
    for _i in _old.asked:
        for _v in small(_q):
            _x = tuple(_v.values())
            assert satisfied(_q, _i, _v) == _old.holds(_i, _x) and _q.result(_i, _v) == _old.result(_i, _x), (_name, _i, _v)
for _name in NEW:
    positional(_name)
for _name, (_, _asked) in ASKED.items():
    for _i, _answer in _asked.items():
        assert any(satisfied(QUERIES[_name], _i, v) for v in small(QUERIES[_name], 12)) == (_answer and _i not in {(10, 100)}) or _i == (10, 100), (_name, _i)


def everything() -> list[Any]:
    scope = ("open M154.HeldAny M163.HeldNames Cleap.Bridge.NegTable",)
    new = [
        M154.Request(kind, f"{name}{i}", f"{name}.replyAny (Request.any ({name}.input {' '.join(map(str, i))})) {M154.RUN}", scope, "HeldNames", name, i, answer)
        for name, (kind, asked) in ASKED.items()
        for i, answer in asked.items()
    ]
    return [r for r in M154.everything() if r.query not in NEW] + new


# The text of a reply, read as a person reads it

TERM = re.compile(r"(?:(?P<times>\d+)·)?(?P<name>[^\W\d][\w#]*|«[^»]+»)|(?P<number>\d+)")


def side(text: str, v: Named) -> int:
    """The number of one side of a displayed guard. A name that isn't in `v` is an error."""
    total = 0
    for part in text.split(" + "):
        m = TERM.fullmatch(part.strip())
        assert m, f"not a term: {part!r}"
        total += int(m["number"]) if m["number"] else int(m["times"] or 1) * v[m["name"]]
    return total


def compared(text: str, v: Named) -> bool:
    for sign in ("≤", "="):
        if f" {sign} " in text:
            left, right = text.split(f" {sign} ")
            a, b = side(left, v), side(right, v)
            return a <= b if sign == "≤" else a == b
    raise AssertionError(f"not a guard: {text!r}")


def text_right(q: Query, i: Numbers, text: str) -> bool:
    """Whether a reply is right about the query, with each number under the name that the text gives to it."""
    first = text.splitlines()[0]
    if m := re.fullmatch(r"has a result: (\d+), with (.*)", first):
        pairs = [x.split(" = ") for x in re.split(r", | and ", m[2])]
        v = {n: int(x) for n, x in pairs}
        return len(pairs) == len(v) and set(v) == set(q.names) and satisfied(q, i, v) and q.result(i, v) == int(m[1])
    assert first.startswith("no result at this input"), first
    guards = [(int(m[1]), m[2]) for x in text.splitlines() if (m := re.fullmatch(r"  guard (\d+): (.*)", x))]
    names = {m["name"] for _, g in guards for x in re.split(r" \+ | ≤ | = ", g) if (m := TERM.fullmatch(x)) and m["name"]}
    if not guards or not names <= set(q.names):
        return False
    tried = small(q)
    return all(compared(g, v) for n, g in guards for v in tried if q.guards[n - 1](i, v)) and not any(all(compared(g, v) for _, g in guards) for v in tried)


def exchanged(text: str, a: str, b: str) -> str:
    """The text with two names exchanged, in the numbers of a result or in the displayed guards."""

    def line(x: str) -> str:
        m = re.fullmatch(r"(has a result: \d+, with |  guard \d+: )(.*)", x)
        return m[1] + re.sub(r"[^\W\d][\w#]*|«[^»]+»", lambda n: {a: b, b: a}.get(n[0], n[0]), m[2]) if m else x

    return "\n".join(map(line, text.splitlines()))


# The runs


def lean(out: Path, name: str, modules: Iterable[str], body: str) -> str:
    return str(M154.lean(out, name, {*modules, "Shared"}, body))


def typed(out: Path) -> None:
    rs = everything()

    def one(k: int) -> list[dict[str, Any]]:
        part = rs[k::JOBS]
        said = lean(out, f"typed-{k}", [r.module for r in part] + ["HeldNames", "HeldAny"], "".join(r.at_place([f'm163_typed "{r.key}" {r.term}']) for r in part))
        got = {r["key"]: r for r in M154.rows(said, "TYPED")}
        assert set(got) == {r.key for r in part}, f"typed-{k}: see its log"
        return [{"set": r.group, "query": r.query, "inputs": r.inputs, "truth": r.truth, **got[r.key]} for r in part]

    with ThreadPoolExecutor(JOBS) as pool:
        M154.write(out / "typed.jsonl", [r for part in pool.map(one, range(JOBS)) for r in part])


def judge(out: Path) -> None:
    """The requests of `names` and `misses` that are answered, those of one query together."""
    answered = {r["key"] for r in M154.load(out / "typed.jsonl") if "direct" in r["plan"] and r["set"] in ("names", "misses")}
    groups: dict[str, list[Any]] = {}
    for r in everything():
        if r.key in answered:
            groups.setdefault(r.query, []).append(r)
    jobs = list(groups.items())

    def one(k: int) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
        part = jobs[k::JOBS]
        said = lean(out, f"judge-{k}", ["HeldNames", "HeldAny"], "".join(g[0].at_place([f'm163_judge "{q}" [{", ".join(r.term for r in g)}]']) for q, g in part))
        subjects = M154.rows(said, "SUBJECT")
        assert len(subjects) == sum(len(g) for _, g in part), f"judge-{k}: see its log"
        return [{**s, "inputs": groups[s["key"]][s["i"]].inputs} for s in subjects], M154.rows(said, "JUDGED")

    with ThreadPoolExecutor(JOBS) as pool:
        parts = list(pool.map(one, range(JOBS)))
    M154.write(out / "subjects.jsonl", [s for p in parts for s in p[0]])
    M154.write(out / "judged.jsonl", [j for p in parts for j in p[1]])


def doubling(out: Path) -> None:
    said = lean(out, "doubling", ["Doubling"], "".join(f"m163_doubling {k}\n" for k in (1, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 30, 100, 200)))
    M154.write(out / "doubling.jsonl", M154.rows(said, "DOUBLED")[2:])


def timed(out: Path, repeat: int) -> None:
    """Each request in all ways, one after the other. The way that is first changes from request to request and from repeat to repeat."""
    rs, ways = everything(), list(WAYS)
    turns = [(rs[0], ways), *((r, [*ways[k:], *ways[:k]]) for i, r in enumerate(rs) for k in [(i + repeat) % len(ways)])]
    body = "".join(r.at_place(f'm143_time "{w}|{r.group}|{r.key}" {WAYS[w]} {r.term}' for w in ws) for r, ws in turns)
    said = M154.rows(lean(out, f"time-{repeat}", [r.module for r in rs] + ["HeldNames", "HeldAny"], body), "TIME")
    assert len(said) == sum(len(ws) for _, ws in turns), "see the log"
    runs = []
    for r in said[len(ways) :]:
        way, group, key = r["key"].split("|", 2)
        [m] = r["said"]
        runs.append({"set": group, "way": way, "request": key, "repeat": repeat, "us": r["us"], "beats": r["beats"], "error": m["error"], "text": m["text"]})
    M154.write(out / f"time-{repeat}.jsonl", runs)
    print(f"repeat {repeat}: {len(runs)} runs, {sum(r['us'] for r in runs) / 1e6:.0f} s", flush=True)


def pack(out: Path) -> None:
    data = HERE / "data"
    data.mkdir(exist_ok=True)
    texts = {name: (out / f"{name}.jsonl").read_bytes() for name in ("typed", "subjects", "judged", "doubling")}
    texts["time"] = b"".join(p.read_bytes() for p in sorted(out.glob("time-*.jsonl")))
    for name, text in texts.items():
        (data / f"{name}.jsonl.xz").write_bytes(lzma.compress(text, preset=9 | lzma.PRESET_EXTREME))


# The tables


def answers(rs: list[dict[str, Any]]) -> None:
    print("## Answers\n\nset | requests | direct: find | any | plan | why the others aren't")
    for name in dict.fromkeys(r["set"] for r in rs):
        part = [r for r in rs if r["set"] == name]
        why = Counter(r["plan"]["why"].split(".")[-1].rstrip(")") for r in part if "direct" not in r["plan"])
        print(" | ".join(map(str, [name, len(part), *(sum("direct" in r[w] for r in part) for w in ("find", "any", "plan")), dict(why)])))
    for r in rs:
        said = {M154.said(r[w]) for w in ("find", "any", "plan")} - {"open"}
        assert len(said) <= 1, f"two answers: {r['key']}"
        assert r["truth"] is None or not said or said == {"yes" if r["truth"] else "no"}, f"wrong: {r['key']}"
        assert r["plan"] == r["any"], f"not step M154's reply: {r['key']}"
    print(f"all {len(rs)}: no wrong answer, and `plan` has the evidence and the text of `any` everywhere")
    print("stopped at the limit: " + ", ".join(r["key"] for r in rs if "limit" in r["plan"].get("why", "")))


def names(rs: list[dict[str, Any]]) -> None:
    print("\n## Names\n\nquery | replies | right | two names exchanged | noticed")
    unnoticed = []
    for name, q in QUERIES.items():
        part = [r for r in rs if r["query"] == name and "direct" in r["plan"]]
        swaps = noticed = 0
        for r in part:
            i, text = tuple(r["inputs"]), r["plan"]["text"]
            assert text_right(q, i, text), f"WRONG NAMES: {r['key']}: {text}"
            for a, b in itertools.combinations(q.names, 2):
                if (other := exchanged(text, a, b)) != text:
                    swaps += 1
                    noticed += (seen := not text_right(q, i, other))
                    if not seen:
                        unnoticed.append(f"{r['key']} {a}/{b}: {text.splitlines()[0]}")
        print(f"{name} | {len(part)} | {len(part)} | {swaps} | {noticed}")
    print("not noticed:", *unnoticed, sep="\n  ")


def verdicts(out: Path) -> None:
    subjects = {(s["key"], s["i"]): s for s in M154.load(out / "subjects.jsonl")}
    assert all(map(M154.rows_agree, subjects.values()))
    count: Counter[tuple[str, str]] = Counter()
    for j in M154.load(out / "judged.jsonl"):
        right = "accepted" if M154.valid(subjects[j["key"], j["i"]], j["evidence"]) else "refused"
        assert j["verdict"] == right, f"{j['key']} {j['i']}, {j['what']}: {j['verdict']}, but {right} in Python"
        count["another request" if j["what"].startswith("from") else j["what"], right] += 1
    print(f"\n## Verdicts\n\n{len(subjects)} requests, {sum(count.values())} verdicts, all as Python says")
    for what in dict.fromkeys(w for w, _ in count):
        print(f"  {what}: accepted {count[what, 'accepted']}, refused {count[what, 'refused']}")


def doubled(out: Path) -> None:
    print("\n## Doublings\n\ndoublings | reader | read | ms | kilo-heartbeats | kernel | ms")
    for r in M154.load(out / "doubling.jsonl"):
        (us, beats), (kernel_us, _) = r["read cost"], r["kernel cost"]
        print(f"{r['k']} | {r['way']} | {r['read']} | {us / 1000:.0f} | {beats} | {r['kernel']} | {kernel_us / 1000:.0f}")


def times(out: Path, rs: list[dict[str, Any]]) -> None:
    runs = [r for p in sorted(out.glob("time-*.jsonl")) for r in M154.load(p)] or M154.load(out / "time.jsonl")
    by: dict[tuple[str, str], dict[str, list[dict[str, Any]]]] = defaultdict(lambda: defaultdict(list))
    for r in runs:
        by[r["set"], r["request"]][r["way"]].append(r)
    mid = {k: {w: (statistics.median(x["us"] for x in xs) / 1000, statistics.median(x["beats"] for x in xs)) for w, xs in ways.items()} for k, ways in by.items()}
    for (s, k), ways in by.items():
        assert len({x["text"] for w in ("any", "plan") for x in ways[w]}) == 1, f"the texts of `any` and `plan` differ: {s} {k}"
    now = {r["key"] for r in rs if "direct" in r["plan"]}
    stopped = {r["key"] for r in rs if "limit" in r["plan"].get("why", "")}
    print(f"\n## Times, medians of {len({r['repeat'] for r in runs})}\n\nset | requests | way | median ms | 90% | most | sum s | sum of kilo-heartbeats")
    groups = {n: [v for (s, _), v in mid.items() if s == n] for n in dict.fromkeys(s for s, _ in mid)}
    groups["answered directly by `plan`"] = [v for (_, k), v in mid.items() if k in now]
    groups["stopped at the search's limit"] = [v for (_, k), v in mid.items() if k in stopped]
    groups["all"] = list(mid.values())
    for name, part in groups.items():
        for w in WAYS:
            xs = sorted(v[w][0] for v in part)
            print(f"{name} | {len(part)} | {w} | {statistics.median(xs):.0f} | {xs[ceil(0.9 * len(xs)) - 1]:.0f} | {xs[-1]:.0f} | {sum(xs) / 1000:.1f} | {sum(v[w][1] for v in part):.0f}")
    print("\nmisses, each repeat in ms: find | any | plan")
    for (s, k), ways in by.items():
        if k in stopped:
            print(f"  {k}: " + " | ".join(", ".join(f"{x['us'] / 1000:.0f}" for x in ways[w]) for w in ("find", "any", "plan")))
    print("\neach request: ms find, any, plan, find again; kilo-heartbeats find, any, plan")
    for (s, k), v in mid.items():
        marks = [f"100 ms above `{w}`" for w in ("find", "any") if v["plan"][0] - v[w][0] > 100]
        print(f"  {s} {k}: {', '.join(f'{v[w][0]:.0f}' for w in WAYS)}; {v['find'][1]:.0f}, {v['any'][1]:.0f}, {v['plan'][1]:.0f} {' and '.join(marks)}".rstrip())
    print(f"\nerrors: {dict(Counter(r['way'] for r in runs if r['error']))}")


def tables(out: Path) -> None:
    rs = M154.load(out / "typed.jsonl")
    answers(rs)
    names(rs)
    verdicts(out)
    doubled(out)
    times(out, rs)


def main(args: list[str]) -> None:
    match args:
        case [("typed" | "judge" | "doubling" | "pack" | "tables") as what, directory]:
            Path(directory).mkdir(parents=True, exist_ok=True)
            {"typed": typed, "judge": judge, "doubling": doubling, "pack": pack, "tables": tables}[what](Path(directory).resolve())
        case ["time", directory, repeat]:
            timed(Path(directory).resolve(), int(repeat))
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
