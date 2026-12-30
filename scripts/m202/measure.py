#!/usr/bin/env python3
"""Step M202: queries whose names have unknowns of their own. PROTOCOL.md has the rules.

    python3 scripts/m202/measure.py make              # writes HeldLocal.lean, the queries; then `lake build` here
    python3 scripts/m202/measure.py time DIR REPEAT   # the requests about them, in one process; REPEAT is 0 to 2
    python3 scripts/m202/measure.py asked DIR         # steps M170's and M174's 877 requests, both ways, each once; three processes
    python3 scripts/m202/measure.py sweep DIR         # step M143A's 941 requests, both ways, each once; three processes
    python3 scripts/m202/measure.py pack DIR          # every record, compressed, into data/
    python3 scripts/m202/measure.py tables DIR        # the tables of the report; DIR may be scripts/m202/data

The runs, and the reader of a displayed guard, are those of the steps before."""

from __future__ import annotations

import dataclasses
import importlib.util
import lzma
import re
import statistics
import sys
from collections import Counter, defaultdict
from collections.abc import Callable
from dataclasses import dataclass
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
WAYS = {"before": "#logic_neg_find", "now": "#m202_find", "before again": "#logic_neg_find"}
SLOWER = 100
"""Milliseconds. A median loss above this is named."""


def load(name: str, path: Path) -> Any:
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec and spec.loader
    module: Any = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


M190 = load("m190_measure", HERE.parent / "m190" / "measure.py")
M179, M178A, M170A, M143 = M190.M179, M190.M178A, M190.M170A, M190.M143
M170A.HERE = M179.HERE = M190.HERE = HERE
M179.WAYS = M190.WAYS = WAYS
Way, spoken, by_search = M179.Way, M190.spoken, M190.by_search

Values = dict[str, int]
Key = tuple[str, str]


@dataclass(frozen=True)
class Query:
    group: str
    name: str
    body: str
    """What stands after `need`, the input."""
    results: Callable[[int], set[int]]
    """All its results, worked out from the text of the query with a loop for each name, **without moving anything**."""
    ways: tuple[Any, ...]
    """Each alternative as a reply should show it: the names of its unknowns, its guards in the order of the moved query, and its result. `None` for one that stays unread."""
    asked: tuple[tuple[int, int | None], ...]
    """Inputs, with the requested value or `None` for any result."""

    @property
    def lean(self) -> str:
        return (
            f"@[logic] def {self.name} : N :=\n  let need : N := free\n  {self.body}\n"
            f"#logic_graph {self.name} public need\n#logic_neg_table {self.name} rules [guardAtom, letFree, guardsClash, alternatives, parity, freeN]\n"
        )

    def truth(self, need: int, value: int | None) -> bool:
        found = self.results(need)
        return bool(found) if value is None else value in found


UP = range(41)
ADD, SUCC = "Cleap.Std.add", "N.succ"


def way(names: str, *guards: Callable[[int, Values], bool], result: Callable[[Values], int]) -> Any:
    return Way(tuple(names.split()), tuple(lambda i, v, g=g: g(i[0], v) for g in guards), lambda _, v: result(v))


def ask(*requests: str) -> tuple[tuple[int, int | None], ...]:
    """`3` asks for any result at the input 3, and `3:8` whether 8 is one."""
    return tuple((int(n), int(v) if v else None) for n, _, v in (r.partition(":") for r in requests))


# `y` of most queries: a number from `need` to 4.
Y = "(let z : N := free; atom!(need ≤ z) &> atom!(z ≤ 4) &> z)"


def ys(n: int) -> set[int]:
    return {z for z in UP if n <= z <= 4}


LOW, HIGH = (lambda n, v: n <= v["z"]), (lambda _, v: v["z"] <= 4)
MATCH = "(match b with | .zero => N.succ .zero | .succ w => w)"

QUERIES = [
    # One name.
    Query("name", "once", f"let y : N := {Y}; {SUCC} y", lambda n: {y + 1 for y in ys(n)}, (way("z", LOW, HIGH, result=lambda v: v["z"] + 1),), ask("2", "4", "5", "2:4", "2:2", "2:6")),
    Query("name", "twice", f"let y : N := {Y}; {ADD} y y", lambda n: {2 * y for y in ys(n)}, (way("z", LOW, HIGH, result=lambda v: 2 * v["z"]),), ask("1", "4", "5", "1:6", "1:5", "1:10")),
    Query(
        "name",
        "pair",
        f"let y : N := (let z : N := free; let w : N := free; atom!(4 * z + 6 * w = need) &> {ADD} z w); {ADD} y y",
        lambda n: {2 * (z + w) for z in UP for w in UP if 4 * z + 6 * w == n},
        (way("z w", lambda n, v: 4 * v["z"] + 6 * v["w"] == n, result=lambda v: 2 * (v["z"] + v["w"])),),
        ask("22", "7", "2", "22:8", "22:10", "22:9"),
    ),
    Query(
        "name",
        "guarded",
        f"let b : N := free; let y : N := {Y}; atom!(b + y = 6) &> atom!(y ≤ b) &> b",
        lambda n: {b for b in UP for y in ys(n) if b + y == 6 and y <= b},
        (way("b z", LOW, HIGH, lambda _, v: v["b"] + v["z"] == 6, lambda _, v: v["z"] <= v["b"], result=lambda v: v["b"]),),
        ask("1", "3", "4", "1:5", "1:3", "1:2"),
    ),
    # Two names, each with a `z` of its own, and names that use others.
    Query(
        "names",
        "two",
        f"let y : N := {Y}; let w : N := {Y}; {ADD} y w",
        lambda n: {y + w for y in ys(n) for w in ys(n)},
        (way("z z#2", LOW, HIGH, lambda n, v: n <= v["z#2"], lambda _, v: v["z#2"] <= 4, result=lambda v: v["z"] + v["z#2"]),),
        ask("2", "4", "5", "2:5", "2:3", "2:9"),
    ),
    Query(
        "names",
        "unequal",
        f"let y : N := {Y}; let w : N := {Y}; atom!(y + 2 ≤ w) &> {ADD} y ({ADD} y w)",
        lambda n: {2 * y + w for y in ys(n) for w in ys(n) if y + 2 <= w},
        (way("z z#2", LOW, HIGH, lambda n, v: n <= v["z#2"], lambda _, v: v["z#2"] <= 4, lambda _, v: v["z"] + 2 <= v["z#2"], result=lambda v: 2 * v["z"] + v["z#2"]),),
        ask("1", "2", "3", "1:6", "1:7", "1:4"),
    ),
    Query(
        "names",
        "chain",
        f"let y : N := {Y}; let w : N := (let z : N := free; atom!(z + 1 ≤ y) &> {ADD} z y); {ADD} w y",
        lambda n: {z + y + y for y in ys(n) for z in UP if z + 1 <= y},
        (way("z z#2", LOW, HIGH, lambda _, v: v["z#2"] + 1 <= v["z"], result=lambda v: v["z#2"] + 2 * v["z"]),),
        ask("0", "4", "5", "3:8", "3:10", "3:5"),
    ),
    Query(
        "names",
        "nested",
        f"let y : N := (let w : N := (let z : N := free; atom!(need ≤ z) &> {ADD} z z); let z : N := free; atom!(w + z ≤ 9) &> {SUCC} ({ADD} w z)); {ADD} y y",
        lambda n: {2 * (2 * u + z + 1) for u in UP if n <= u for z in UP if 2 * u + z <= 9},
        (way("z z#2", LOW, lambda _, v: 2 * v["z"] + v["z#2"] <= 9, result=lambda v: 2 * (2 * v["z"] + v["z#2"] + 1)),),
        ask("2", "4", "5", "2:12", "2:13", "4:16"),
    ),
    # Shadowing, and an outer unknown inside the value.
    Query(
        "scope",
        "hidden",
        f"let z : N := free; let y : N := {Y}; atom!(5 ≤ z) &> atom!(z ≤ 6) &> {ADD} z y",
        lambda n: {z + y for z in (5, 6) for y in ys(n)},
        (way("z z#2", lambda n, v: n <= v["z#2"], lambda _, v: v["z#2"] <= 4, lambda _, v: 5 <= v["z"], lambda _, v: v["z"] <= 6, result=lambda v: v["z"] + v["z#2"]),),
        ask("2", "4", "5", "2:7", "2:6", "2:11"),
    ),
    Query(
        "scope",
        "outer",
        f"let b : N := free; let y : N := (let z : N := free; atom!(z + need ≤ b) &> {ADD} z b); atom!(b ≤ 5) &> {ADD} y b",
        lambda n: {z + 2 * b for b in range(6) for z in UP if z + n <= b},
        (way("b z", lambda n, v: v["z"] + n <= v["b"], lambda _, v: v["b"] <= 5, result=lambda v: v["z"] + 2 * v["b"]),),
        ask("2", "5", "6", "2:7", "2:14", "2:3"),
    ),
    Query(
        "scope",
        "beside",
        f"(let y : N := {Y}; {ADD} y y) <|> (let z : N := free; atom!(z + 3 = need) &> z)",
        lambda n: {2 * y for y in ys(n)} | {z for z in UP if z + 3 == n},
        (way("z", LOW, HIGH, result=lambda v: 2 * v["z"]), way("z", lambda n, v: v["z"] + 3 == n, result=lambda v: v["z"])),
        ask("1", "6", "2", "4:1", "4:8", "4:7"),
    ),
    # Choices.
    Query(
        "choice",
        "inside",
        f"let y : N := ({Y} <|> (let z : N := free; atom!(z = need + 5) &> z)); {ADD} y y",
        lambda n: {2 * y for y in ys(n)} | {2 * (n + 5)},
        (way("z", LOW, HIGH, result=lambda v: 2 * v["z"]), way("z", lambda n, v: v["z"] == n + 5, result=lambda v: 2 * v["z"])),
        ask("1", "5", "1:6", "1:12", "1:7", "5:8"),
    ),
    Query(
        "choice",
        "partner",
        f"let b : N := free; (atom!(need ≤ b) &> atom!(b ≤ 20) &> {MATCH}) <|> (let y : N := {Y}; {ADD} y y)",
        lambda n: {b - 1 if b else 1 for b in range(n, 21)} | {2 * y for y in ys(n)},
        (None, way("b z", LOW, HIGH, result=lambda v: 2 * v["z"])),
        ask("2", "21", "2:6", "2:19", "2:20", "5:3"),
    ),
    # The guard of `y` can't hold, and no result needs it. If it were moved, the first alternative would lose its result.
    Query(
        "choice",
        "idle",
        f"(let b : N := free; let y : N := (let z : N := free; atom!(z + 1 ≤ z) &> z); atom!(b = need) &> b) <|> (let y : N := {Y}; {ADD} y y)",
        lambda n: {n} | {2 * y for y in ys(n)},
        (way("b", lambda n, v: v["b"] == n, result=lambda v: v["b"]), way("z", LOW, HIGH, result=lambda v: 2 * v["z"])),
        ask("1", "5", "3:8", "3:3", "3:5", "5:8"),
    ),
    # Outside: a match in the value, a name that only a match asks for, and nine alternatives. Everything must stay.
    Query(
        "outside",
        "value",
        f"let y : N := (let b : N := free; atom!(need ≤ b) &> atom!(b ≤ 6) &> {MATCH}); {ADD} y y",
        lambda n: {2 * (b - 1 if b else 1) for b in range(n, 7)},
        (None,),
        ask("2", "7", "2:4", "2:5"),
    ),
    Query(
        "outside",
        "unsure",
        f"let b : N := free; let y : N := {Y}; atom!(b = need) &> (match b with | .zero => y | .succ w => w)",
        lambda n: {n - 1} if n else ys(0),
        (None,),
        ask("3", "0", "3:2", "3:4"),
    ),
    Query(
        "outside",
        "nine",
        f"let y : N := {Y}; " + " <|> (".join([f"{ADD} y y", *(f"atom!(y = {k}) &> y" for k in range(8))]) + ")" * 8,
        lambda n: {2 * y for y in ys(n)} | ys(n),
        (None,),
        ask("1", "5", "1:3", "1:7"),
    ),
]


def from_m190() -> list[Query]:
    """The queries of step M190 with its alternative `H`, whose name has an unknown of its own. They were written for that step. The names `a`, `b` and `x` are bound before the alternatives."""
    names = (*M190.NAMES, "z")
    read = {k: a.way and dataclasses.replace(a.way, names=M190.NAMES) for k, a in M190.ALTERNATIVES.items()}
    read["H"] = Way(names, (lambda i, v: i[0] <= 3 * v["z"], lambda _, v: v["z"] <= 7), lambda _, v: 2 * v["z"])

    def one(q: Any) -> Query:
        lean = q.lean.split(":= free\n", 1)[1].split("\n#logic_graph")[0].strip()
        lets = "; ".join(f"let {x} : N := free" for x in M190.NAMES)
        return Query("m190", f"{q.group}_{q.ways}", f"{lets}\n  {lean}", lambda n: set().union(*(M190.ALTERNATIVES[w].values(n) for w in q.ways)), tuple(read[w] for w in q.ways), q.asked)

    return [one(q) for q in M190.QUERIES if "H" in q.ways and q.group in ("easy", "hard", "two", "none")]


QUERIES += from_m190()


def asked_of() -> dict[Key, tuple[Query, int, int | None]]:
    return {(q.group, f"{q.name}({n})" + ("" if v is None else f" {v}")): (q, n, v) for q in QUERIES for n, v in q.asked}


def held() -> list[Any]:
    out = []
    for (group, key), (q, need, value) in asked_of().items():
        term = f"replyAny (Request.any ({q.name}.input {need}))" if value is None else f"reply (Request.value ({q.name}.input {need}) (.ofNat {value}))"
        run = M178A.RUN.format(q.name)
        out.append(M190.Request(group, key, f"{q.name}.{term} {run}", ("open M202.Held Cleap.Bridge.NegTable",), "HeldLocal", q.name, (need,), q.truth(need, value)))
    return out


def make() -> None:
    head = "import Cleap.Bridge.AddRefRec\nimport Cleap.Bridge.M202Find\n\n/-! The queries of step M202, written by `measure.py`. -/\n\nopen Cleap.Std (N)\nopen Cleap.Bridge Cleap.Bridge.NegTable\n\nnamespace M202.Held\n\n"
    (HERE / "HeldLocal.lean").write_text(head + "\n".join(q.lean for q in QUERIES) + "\nend M202.Held\n")


def timed(out: Path, repeat: int) -> None:
    M179.everything = lambda: [M190.Everything(r) for r in held()]
    M179.timed(out, repeat)


# A reply, read from its text as a person reads it


def right(q: Query, need: int, value: int | None, text: str) -> bool:
    """Whether a reply of the search is right about the query, with each number under the name and the alternative that the text gives to it."""
    k = len(q.ways)
    first, *rest = text.splitlines()
    ways = q.ways
    if m := re.fullmatch(r"has a result: (\d+)(?:, by alternative (\d+) of (\d+))?, with (.*)", first):
        w, r = ways[int(m[2] or 1) - 1], int(m[1])
        v = {n: int(y) for n, y in (p.split(" = ") for p in re.split(r", | and ", m[4]))}
        return int(m[3] or 1) == k and w is not None and value in (None, r) and set(v) == set(w.names) and all(g((need,), v) for g in w.guards) and w.result((need,), v) == r

    def told(w: Any, lines: list[str]) -> bool:
        return w is not None and M179.conflict_right(M179.Asked(None, (w,), (need,), -1 if value is None else value, False), w, lines)

    if k == 1:
        return first.startswith("no result at this input" if value is None else "this value is excluded") and told(ways[0], [x for x in rest if x.startswith("  ")])
    parts: list[tuple[str, list[str]]] = []
    for line in rest:
        if m := re.match(rf"alternative (\d+) of {k}\b", line):
            assert int(m[1]) == len(parts) + 1, line
            parts.append((line, []))
        elif line.startswith("  "):
            parts[-1][1].append(line)
    unread = [i for i, (head, _) in enumerate(parts) if "it isn't a plain list" in head]
    if len(parts) != k or unread != [i for i, w in enumerate(ways) if w is None] or bool(unread) != first.startswith("undecided"):
        return False
    return all(i in unread or told(w, lines) for i, (w, (_, lines)) in enumerate(zip(ways, parts, strict=True)))


# The tables


def end(text: str) -> str:
    said = spoken(text)
    return "open" if said == "open" else f"{said}, {'search' if by_search(text) else 'table'}"


def times(out: Path) -> None:
    asked = asked_of()
    runs = [r for p in sorted(out.glob("time-*.jsonl")) for r in M143.load(p)] or M143.load(out / "time.jsonl")
    by: dict[Key, dict[str, list[dict[str, Any]]]] = defaultdict(lambda: defaultdict(list))
    for r in runs:
        by[r["set"], r["request"]][r["way"]].append(r)
    assert by.keys() == asked.keys()
    for k, ws in by.items():
        assert all(len({x["text"] for x in xs}) == 1 for xs in ws.values()), f"two texts: {k}"
    text = {k: {w: xs[0]["text"] for w, xs in ws.items()} for k, ws in by.items()}
    mid = {k: {w: (statistics.median(x["us"] for x in xs) / 1000, statistics.median(x["beats"] for x in xs)) for w, xs in ws.items()} for k, ws in by.items()}
    state = {k: (end(t["before"]), end(t["now"])) for k, t in text.items()}
    faults: list[tuple[Any, ...]] = []
    read = 0
    for k, (q, need, value) in asked.items():
        truth = "yes" if q.truth(need, value) else "no"
        was, now = (s.split(",")[0] for s in state[k])
        if was not in ("open", truth) or now not in ("open", truth) or (was != "open" and now == "open"):
            faults.append((k, truth, was, now))
        if all(w is None for w in q.ways) and text[k]["now"] != text[k]["before"]:
            faults.append((k, "another text"))
        if said := text[k]["now"].split("asked the query's table")[0].strip():
            read += 1
            if not right(q, need, value, said):
                faults.append((k, said))
    print(f"## Names with unknowns of their own: {len(by)} requests about {len(QUERIES)} queries, medians of {len({r['repeat'] for r in runs})}\n")
    print(f"wrong, lost or with a wrong text: {len(faults)} {faults or ''}\ntexts of the search read back: {read}")
    print("\nbefore to now: " + "; ".join(f"{a} to {b}: {n}" for (a, b), n in sorted(Counter(state.values()).items())))
    print(f"\nset | requests | true | answered: before | now | s: {' | '.join(WAYS)} | kilo-heartbeats: before | now")
    for group in [*dict.fromkeys(g for g, _ in by), "all"]:
        keys = [k for k in by if group in (k[0], "all")]
        done = [sum(state[k][j] != "open" for k in keys) for j in (0, 1)]
        seconds = " | ".join(f"{sum(mid[k][w][0] for k in keys) / 1000:.1f}" for w in WAYS)
        beats = " | ".join(f"{sum(mid[k][w][1] for k in keys):.0f}" for w in ("before", "now"))
        print(f"{group} | {len(keys)} | {sum(asked[k][0].truth(*asked[k][1:]) for k in keys)} | {done[0]} | {done[1]} | {seconds} | {beats}")
    print(f"\nwhat it costs, by the end before and now: requests; median ms {', '.join(WAYS)}; the 90th of 100 before, now; the most lost")
    for ends in sorted(set(state.values())):
        for outside in (False, True):
            keys = [k for k in by if state[k] == ends and (text[k]["now"] == text[k]["before"]) == outside]
            if keys:
                lost = max(keys, key=lambda k: mid[k]["now"][0] - mid[k]["before"][0])
                tail = [sorted(mid[k][w][0] for k in keys)[(9 * len(keys) - 1) // 10] for w in ("before", "now")]
                print(
                    f"  {ends[0]} to {ends[1]}{' (same text)' if outside else ''}: {len(keys)}; {', '.join(f'{statistics.median(mid[k][w][0] for k in keys):.0f}' for w in WAYS)}; "
                    f"{tail[0]:.0f}, {tail[1]:.0f}; {mid[lost]['now'][0] - mid[lost]['before'][0]:.0f} ms, {lost[0]} {lost[1]}"
                )
    slower = sorted(((mid[k]["now"][0] - mid[k]["before"][0], k) for k in by), reverse=True)
    print(f"\nmore than {SLOWER} ms slower: " + ("; ".join(f"{s} {k} {d:.0f} ms" for d, (s, k) in slower if d > SLOWER) or "none"))
    noise = max(by, key=lambda k: abs(mid[k]["before again"][0] - mid[k]["before"][0]))
    print(f"the largest difference of the command from itself: {abs(mid[noise]['before again'][0] - mid[noise]['before'][0]):.0f} ms, {noise[0]} {noise[1]}")
    print("\neach request: truth; before; now; ms before, now, before again; kilo-heartbeats before, now")
    for k, v in mid.items():
        q, need, value = asked[k]
        print(f"  {k[0]} {k[1]}: {'yes' if q.truth(need, value) else 'no'}; {state[k][0]}; {state[k][1]}; {', '.join(f'{v[w][0]:.0f}' for w in WAYS)}; {v['before'][1]:.0f}, {v['now'][1]:.0f}")


def pack(out: Path) -> None:
    data = HERE / "data"
    data.mkdir(exist_ok=True)
    texts = {name: (out / f"{name}.jsonl").read_bytes() for name in ("asked", "sweep")}
    texts["time"] = b"".join(p.read_bytes() for p in sorted(out.glob("time-*.jsonl")))
    for name, text in texts.items():
        (data / f"{name}.jsonl.xz").write_bytes(lzma.compress(text, preset=9 | lzma.PRESET_EXTREME))


def tables(out: Path) -> None:
    times(out)
    M190.recorded(out)


def main(args: list[str]) -> None:
    match args:
        case ["make"]:
            make()
        case [("asked" | "sweep" | "pack" | "tables") as what, directory]:
            Path(directory).mkdir(parents=True, exist_ok=True)
            {"asked": M190.asked, "sweep": M170A.sweep, "pack": pack, "tables": tables}[what](Path(directory).resolve())
        case ["time", directory, repeat]:
            Path(directory).mkdir(parents=True, exist_ok=True)
            timed(Path(directory).resolve(), int(repeat))
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
