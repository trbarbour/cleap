#!/usr/bin/env python3
"""Step M178: queries with choices between sums. PROTOCOL.md has the rules.

    python3 scripts/m178/measure.py run DIR      # every request with both commands, five turns; one process
    python3 scripts/m178/measure.py tables FILE  # the tables of the report; FILE is DIR/runs.jsonl or scripts/m178/runs.jsonl.xz

First `lake build` here. The reader of displayed guards is step M163's (`scripts/m163/measure.py`)."""

from __future__ import annotations

import itertools
import importlib.util
import json
import lzma
import re
import statistics
import subprocess
import sys
from collections.abc import Callable, Iterator
from dataclasses import dataclass
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent


def step_m163() -> Any:
    spec = importlib.util.spec_from_file_location("m163_measure", HERE.parent / "m163" / "measure.py")
    assert spec and spec.loader
    module: Any = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


Numbers = tuple[int, ...]
Named = dict[str, int]
Guard = Callable[[Numbers, Named], bool]
Result = Callable[[Numbers, Named], int]


@dataclass(frozen=True)
class Alternative:
    """The guards in the order of the query, as it is written: those before the choice first."""

    guards: tuple[Guard, ...]
    result: Result


@dataclass(frozen=True)
class Query:
    names: tuple[str, ...]
    alternatives: tuple[Alternative, ...]
    asked: dict[Numbers, bool]
    """The inputs, and whether there is a result, worked out by hand."""
    searched: bool = True


def named_choices(k: int, picks: str, guards: Callable[[tuple[str, ...]], tuple[Guard, ...]], result: Callable[[tuple[str, ...]], Result]) -> tuple[Alternative, ...]:
    return tuple(Alternative(guards(p), result(p)) for p in itertools.product(picks, repeat=k))


def total(p: tuple[str, ...]) -> Result:
    return lambda _, v: sum(v[x] for x in p)


def ride(bound_on_cars: bool) -> tuple[Alternative, ...]:
    few: Guard = lambda i, v: v["v"] <= i[1]
    cars: tuple[Guard, ...] = (lambda i, v: i[0] <= 4 * v["v"],)
    return (Alternative((few, lambda i, v: i[0] <= 7 * v["v"], lambda _, v: 3 <= v["v"]), lambda _, v: v["v"]), Alternative((few, *cars) if bound_on_cars else cars, lambda _, v: 2 * v["v"]))


def pair_up() -> tuple[Alternative, ...]:
    def common(x: str) -> tuple[Guard, ...]:
        return (lambda _, v: v["a"] + 3 == v["b"], lambda i, v: i[0] <= 2 * v[x], lambda i, v: 2 * v[x] + v["a"] <= i[1])

    def both(x: str) -> tuple[Alternative, ...]:
        return Alternative(common(x), lambda _, v: 2 * v[x]), Alternative((*common(x), lambda _, v: v["b"] <= 4), lambda _, v: 2 * v[x] + v["b"])

    return (*both("a"), *both("b"))


def trap(size: int, result: Result) -> Alternative:
    return Alternative((lambda i, v: i[0] <= v["t"], lambda i, v: size * (v["a"] + v["b"]) + i[1] <= size * v["t"], lambda _, v: size * v["t"] <= size * (v["a"] + v["b"]) + size - 1), result)


QUERIES: dict[str, Query] = {
    "ride": Query(("v",), ride(True), {(14, 3): True, (21, 3): True, (22, 3): False, (12, 2): False, (8, 2): True, (0, 0): True}),
    "rideLoose": Query(("v",), ride(False), {(14, 3): True, (22, 3): True, (12, 2): True, (10**9, 0): True}),
    "tariff": Query(
        ("u",),
        (
            Alternative((lambda i, v: i[0] <= v["u"], lambda i, v: 3 * v["u"] + 20 <= i[1]), lambda _, v: v["u"]),
            Alternative((lambda i, v: i[0] <= v["u"], lambda i, v: 5 * v["u"] <= i[1], lambda _, v: v["u"] <= 8), lambda _, v: v["u"]),
        ),
        {(5, 25): True, (9, 47): True, (9, 46): False, (8, 40): True, (6, 29): False},
    ),
    "pack3": Query(
        ("a", "b"),
        (
            Alternative((lambda i, v: 6 * v["a"] + 10 * v["b"] == i[0],), lambda _, v: v["a"] + v["b"]),
            Alternative((lambda i, v: 15 * v["a"] == i[0],), lambda _, v: v["a"]),
            Alternative((lambda i, v: 14 * v["a"] + 21 * v["b"] == i[0], lambda _, v: 1 <= v["a"]), lambda _, v: v["a"] + v["b"]),
        ),
        {(16,): True, (45,): True, (35,): True, (21,): False, (13,): False, (8,): False},
    ),
    "pairUp": Query(("a", "b"), pair_up(), {(6, 6): True, (7, 9): True, (7, 8): False, (2, 3): True, (9, 12): True, (9, 11): False}),
    "eight": Query(
        ("a", "b"),
        named_choices(3, "ab", lambda p: (lambda _, v: v["a"] <= 2, lambda _, v: v["b"] <= 5, lambda i, v: i[0] <= sum(v[x] for x in p)), total),
        {(6,): True, (12,): True, (15,): True, (16,): False},
    ),
    "wall": Query(
        ("t", "a", "b"),
        (trap(1700, lambda _, v: v["a"] + v["b"]), Alternative((lambda i, v: i[0] <= v["a"], lambda _, v: v["a"] <= 4), lambda _, v: v["a"])),
        {(4, 1): True, (5, 1): False, (5, 0): True, (0, 1): True, (30, 900): False},
    ),
    "walls": Query(("t", "a", "b"), (trap(1700, lambda _, v: v["a"] + v["b"]), trap(2300, lambda _, v: v["a"])), {(5, 0): True, (5, 1): False, (12, 1000): False}),
    "plain": Query(
        ("a", "b"),
        (Alternative((lambda i, v: i[0] <= v["a"] + 2 * v["b"], lambda i, v: v["a"] + 2 * v["b"] <= i[1], lambda _, v: 3 * v["a"] == v["b"]), lambda _, v: v["a"] + 2 * v["b"]),),
        {(5, 8): True, (8, 13): False, (0, 0): True},
    ),
    "nine": Query(
        ("a", "b", "c"),
        named_choices(2, "abc", lambda p: (lambda i, v: i[0] <= sum(v[x] for x in p), lambda _, v: v["a"] <= 3, lambda _, v: v["b"] <= 3, lambda _, v: v["c"] <= 3), total),
        {(5,): True, (7,): False},
        searched=False,
    ),
}


def small(q: Query, most: int) -> Iterator[Named]:
    return (dict(zip(q.names, x, strict=True)) for x in itertools.product(range(most + 1), repeat=len(q.names)))


def holds(a: Alternative, i: Numbers, v: Named) -> bool:
    return all(g(i, v) for g in a.guards)


# The answers by hand agree with all numbers up to 12.
for _name, _q in QUERIES.items():
    for _i, _answer in _q.asked.items():
        assert any(holds(a, _i, v) for v in small(_q, 12) for a in _q.alternatives) == _answer or _i[0] == 10**9, (_name, _i)


def key(name: str, i: Numbers) -> str:
    return f"{name}({', '.join(map(str, i))})"


REQUESTS = {key(name, i): (name, i) for name, q in QUERIES.items() for i in q.asked}


def run(out: Path, turns: int = 5) -> None:
    """The first request is asked twice, and its first record is dropped: it pays for what Lean loads once."""
    out = out.resolve()  # Lean runs in another directory.
    out.mkdir(parents=True, exist_ok=True)

    def ask(k: str) -> str:
        name, i = REQUESTS[k]
        return f'm178_time "{k}" {turns} {name}.replyAny (Request.any ({name}.input {" ".join(map(str, i))})) (⟨0, Cleap.Bridge.defaultSchedule, 2⟩ : RunReport {name}.ctx {name}.L)\n'

    keys = list(REQUESTS)
    path = out / "runs.lean"
    path.write_text("import Shared\nimport Held\nopen Cleap.Bridge Cleap.Bridge.NegTable M178.Held\n" + "".join(map(ask, [keys[0], *keys])))
    r = subprocess.run(["lake", "env", "lean", str(path)], cwd=HERE, capture_output=True, text=True, check=False)
    (out / "runs.log").write_text(r.stdout + r.stderr)
    records = [json.loads(x.removeprefix("M178 ")) for x in r.stdout.splitlines() if x.startswith("M178 ")][1:]
    assert r.returncode == 0 and [x["key"] for x in records] == keys, f"see {out}/runs.log"
    (out / "runs.jsonl").write_text("".join(json.dumps(x, ensure_ascii=False) + "\n" for x in records))


# A reply, read from its text as a person reads it


def conflict_right(m163: Any, q: Query, a: Alternative, i: Numbers, lines: list[str]) -> bool:
    """Each displayed guard follows from the alternative's guard with that number, and together they fail, on all numbers up to 8."""
    shown = []
    for line in lines:
        m = re.fullmatch(r"  guard (\d+): (.*)", line)
        assert m, line
        if int(m[1]) > len(a.guards):
            return False
        shown.append((a.guards[int(m[1]) - 1], m[2]))
    vs = list(small(q, 8))
    return bool(shown) and all(m163.compared(t, v) for g, t in shown for v in vs if g(i, v)) and not any(all(m163.compared(t, v) for _, t in shown) for v in vs)


def right(m163: Any, name: str, i: Numbers, text: str) -> bool:
    q = QUERIES[name]
    k = len(q.alternatives)
    first, *rest = text.splitlines()
    if m := re.fullmatch(r"has a result: (\d+)(?:, by alternative (\d+) of (\d+))?, with (.*)", first):
        assert k == 1 or int(m[3]) == k
        a = q.alternatives[int(m[2] or 1) - 1]
        v = {n: int(x) for n, x in (p.split(" = ") for p in re.split(r", | and ", m[4]))}
        return set(v) == set(q.names) and holds(a, i, v) and a.result(i, v) == int(m[1])
    assert first.startswith(("no result at this input", "undecided by the fast search")), first
    if k == 1:
        return conflict_right(m163, q, q.alternatives[0], i, [x for x in rest if x.startswith("  ")])
    parts: dict[int, list[str] | None] = {}
    last = 0
    for line in rest:
        if m := re.match(r"alternative (\d+) of (\d+)(, since these| has no result| is open)", line):
            assert int(m[2]) == k
            last = int(m[1])
            parts[last] = None if m[3] == " is open" else []
        elif line.startswith("  "):
            now = parts[last]
            assert now is not None
            now.append(line)
    # "No result" has evidence against every alternative, and an open reply has at least one that is open.
    whole = all(p is not None for p in parts.values())
    return sorted(parts) == list(range(1, k + 1)) and whole == first.startswith("no result") and all(conflict_right(m163, q, q.alternatives[j - 1], i, p) for j, p in parts.items() if p is not None)


def changed(text: str) -> Iterator[tuple[str, str]]:
    """The reply with something wrong in it: every two alternatives exchanged, and each number of a result one larger."""
    for j, k in itertools.combinations(sorted(set(re.findall(r"alternative (\d+) of", text)) | ({"1", "2"} if "alternative" in text else set())), 2):
        yield f"alternatives {j} and {k} exchanged", re.sub(r"alternative (\d+) of", lambda m: f"alternative {({j: k, k: j}).get(m[1], m[1])} of", text)
    if text.startswith("has a result"):
        first, *rest = text.splitlines()
        for m in re.finditer(r"(?<=: |= )\d+", first):
            yield f"{m[0]} at {m.start()} one larger", "\n".join([first[: m.start()] + str(int(m[0]) + 1) + first[m.end() :], *rest])


def answer(text: str) -> bool | None:
    said = [x.split(":", 2)[1].strip() if x.startswith("answered by") else x for x in text.splitlines()]
    if any(x.startswith(("has a result", "answered: has a result")) for x in said):
        return True
    return False if any(x.startswith("no result") for x in said) else None


def tables(file: Path) -> None:
    text = lzma.decompress(file.read_bytes()).decode() if file.suffix == ".xz" else file.read_text()
    m163 = step_m163()
    totals = {w: [0.0, 0.0] for w in ("find", "fast", "choice")}
    counts = {w: {True: 0, False: 0, None: 0} for w in totals}
    slower = []
    noticed = 0
    missed: list[str] = []
    print("request | truth | #logic_neg_find | #m178_find | right | ms: find, fast part, choice | beats (millions): find, choice")
    for x in map(json.loads, text.splitlines()):
        name, i = REQUESTS[x["key"]]
        q, truth, said = QUERIES[name], QUERIES[name].asked[i], x["texts"]
        got = {w: answer(said[w]) for w in totals}
        assert all(g is None or g == truth for g in got.values()), f"a wrong answer: {x['key']}"
        ms = {w: statistics.median(c[0] for u, c in x["runs"] if u == w) / 1000 for w in totals}
        beats = {w: statistics.median(c[1] for u, c in x["runs"] if u == w) / 1000 for w in totals}
        checked = right(m163, name, i, said["fast"]) if q.searched else said["fast"].startswith("not searched")
        assert checked, f"a wrong text: {x['key']}\n{said['fast']}"
        if len(q.alternatives) == 1:
            assert said["find"] == said["choice"] == said["fast"], x["key"]
        if q.searched:
            for what, wrong in changed(said["fast"]):
                noticed += (seen := not right(m163, name, i, wrong))
                missed += [] if seen else [f"{x['key']}: {what}"]
        for w in totals:
            totals[w][0] += ms[w]
            totals[w][1] += beats[w]
            counts[w][got[w]] += 1
        if ms["choice"] - ms["find"] > 100:
            slower.append(f"{x['key']} {ms['choice'] - ms['find']:.0f} ms")
        words = {True: "yes", False: "no", None: "open"}
        print(f"{x['key']} | {words[truth]} | {words[got['find']]} | {words[got['choice']]} | {'yes' if checked else 'no'} | {ms['find']:.0f}, {ms['fast']:.0f}, {ms['choice']:.0f} | {beats['find']:.1f}, {beats['choice']:.1f}")
    for w, (t, b) in totals.items():
        print(f"{w}: yes {counts[w][True]}, no {counts[w][False]}, open {counts[w][None]}; {t:.0f} ms, {b:.0f} million beats")
    print("more than 100 ms slower:", "; ".join(slower) or "none")
    print(f"changed replies: {noticed} noticed, {len(missed)} not noticed")
    print("\n".join(missed))


def main(args: list[str]) -> None:
    match args:
        case ["run", out]:
            run(Path(out))
        case ["tables", file]:
            tables(Path(file))
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
