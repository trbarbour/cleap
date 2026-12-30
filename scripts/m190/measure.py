#!/usr/bin/env python3
"""Step M190: queries with choices where an alternative isn't read. PROTOCOL.md has the rules.

    python3 scripts/m190/measure.py make              # writes HeldUnread.lean, the queries; then `lake build` here
    python3 scripts/m190/measure.py time DIR REPEAT   # the requests about them, in one process; REPEAT is 0 to 2
    python3 scripts/m190/measure.py late DIR REPEAT   # the same for the queries that were added after the freeze
    python3 scripts/m190/measure.py parts DIR         # the parts of every fourth request that the table is asked for in the end; after the times
    python3 scripts/m190/measure.py asked DIR         # steps M170's and M174's 877 requests, both ways, each once; three processes
    python3 scripts/m190/measure.py sweep DIR         # step M143A's 941 requests, both ways, each once; three processes
    python3 scripts/m190/measure.py pack DIR          # every record, compressed, into data/
    python3 scripts/m190/measure.py tables DIR        # the tables of the report; DIR may be scripts/m190/data

The runs and the reader of a displayed guard are those of the steps before."""

from __future__ import annotations

import dataclasses
import importlib.util
import itertools
import lzma
import re
import statistics
import sys
from collections import Counter, defaultdict
from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
WAYS = {"before": "#logic_neg_find", "now": "#m190_find", "before again": "#logic_neg_find"}
SLOWER = 100
"""Milliseconds. A median loss above this is named."""


def load(name: str, path: Path) -> Any:
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec and spec.loader
    module: Any = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


M179 = load("m179_measure", HERE.parent / "m179" / "measure.py")
M170A, M143, M178A, M174 = M179.M170A, M179.M143, M179.M178A, M179.M174
M170A.HERE = M179.HERE = HERE
M179.WAYS = WAYS
Request, Way = M174.M163.M154.Request, M179.Way
spoken, by_search = M178A.spoken, M178A.by_search

# The alternatives. All have the outer unknowns `a`, `b` and `x`, and `need` is the input.

NAMES = ("a", "b", "x")
Numbers = tuple[int, ...]
Truth = Callable[[int], set[int]]


@dataclass(frozen=True)
class Alternative:
    text: str
    values: Truth
    """All its results up to `MOST` at the input."""
    way: Any = None
    """Its guards and result, or `None` if it isn't read."""


MOST = 60


def read(text: str, guards: tuple[Any, ...], result: Any, top: int = MOST) -> Alternative:
    """A plain list of guards. Its results are found by trying numbers up to `top`, where `x` isn't used."""

    def values(need: int) -> set[int]:
        vs = ({"a": a, "b": b, "x": 0} for a, b in itertools.product(range(top + 1), repeat=2))
        return {r for v in vs if all(g((need,), v) for g in guards) and (r := result((need,), v)) <= MOST}

    return Alternative(text, values, Way(NAMES, guards, result))


ALTERNATIVES: dict[str, Alternative] = {
    # Easy, and read by the table too.
    "A": read("atom!(need ≤ a) &> atom!(a ≤ 3) &> Cleap.Std.add a a", (lambda i, v: i[0] <= v["a"], lambda _, v: v["a"] <= 3), lambda _, v: 2 * v["a"]),
    "B": read(
        "atom!(need ≤ 2 * a) &> atom!(a ≤ 5) &> atom!(b ≤ 2) &> N.succ (Cleap.Std.add a b)",
        (lambda i, v: i[0] <= 2 * v["a"], lambda _, v: v["a"] <= 5, lambda _, v: v["b"] <= 2),
        lambda _, v: v["a"] + v["b"] + 1,
    ),
    # An equation, and guards that share out a number between two unknowns.
    "E": read("atom!(4 * a + 6 * b = need) &> Cleap.Std.add a b", (lambda i, v: 4 * v["a"] + 6 * v["b"] == i[0],), lambda _, v: v["a"] + v["b"]),
    "S": read(
        "atom!(need ≤ a + b) &> atom!(a + b ≤ 9) &> atom!(b ≤ 2 * a) &> atom!(2 * a ≤ b + 1) &> Cleap.Std.add a (Cleap.Std.add a b)",
        (lambda i, v: i[0] <= v["a"] + v["b"], lambda _, v: v["a"] + v["b"] <= 9, lambda _, v: v["b"] <= 2 * v["a"], lambda _, v: 2 * v["a"] <= v["b"] + 1),
        lambda _, v: 2 * v["a"] + v["b"],
    ),
    # The guards of `stops` (step M178), which nothing satisfies: `1 ≤ 9 · (a - 3b) ≤ 2`. The table can't settle it. The protocol says that the search stops, but since step M182A it has evidence.
    "T": Alternative(
        "atom!(1000000000000 ≤ 200000000009 * a + 1000000000015 * b) &> atom!(9 * a + x ≤ 27 * b + 3) &> atom!(1 ≤ x) &> atom!(27 * b + x ≤ 9 * a) &> a",
        lambda _: set(),
        M179.trap(NAMES, 200000000009, 1000000000015, 10**12, 9, "a", "b", lambda _, v: v["a"]),
    ),
    # Added after the freeze: an equation whose search does stop (step M182A's `stuck`). It has a result, found by trying all numbers.
    "K": Alternative(
        "atom!(1981 * a + 182 * b + 315 * c + 354 * d = 6933) &> a",
        lambda _: {a for a in range(4) for b in range(39) for c in range(23) if (left := 6933 - 1981 * a - 182 * b - 315 * c) >= 0 and left % 354 == 0},
        Way(NAMES, (lambda _, v: 1981 * v["a"] + 182 * v["b"] + 315 * v["c"] + 354 * v["d"] == 6933,), lambda _, v: v["a"]),
    ),
    # Not read: the result is a match; a name for a match, in a guard; an unknown bound inside the value of a name.
    "M": Alternative("atom!(need ≤ b) &> atom!(b ≤ 20) &> (match b with | .zero => N.succ .zero | .succ w => w)", lambda n: {b - 1 if b else 1 for b in range(n, 21)}),
    "G": Alternative("let y : N := (match b with | .zero => a | .succ w => w); atom!(need ≤ y) &> atom!(y ≤ 12) &> Cleap.Std.add y y", lambda n: {2 * y for y in range(n, 13)}),
    "H": Alternative("let y : N := (let z : N := free; atom!(need ≤ 3 * z) &> atom!(z ≤ 7) &> z); Cleap.Std.add y y", lambda n: {2 * z for z in range(8) if n <= 3 * z}),
}


@dataclass(frozen=True)
class Query:
    group: str
    ways: str
    """The alternatives in their order."""
    asked: tuple[tuple[int, int | None], ...]
    """Inputs, with the requested value or `None` for any result."""

    @property
    def name(self) -> str:
        return f"{self.group}_{self.ways}"

    @property
    def unknowns(self) -> tuple[str, ...]:
        return (*NAMES, "c", "d") if "K" in self.ways else NAMES

    @property
    def lean(self) -> str:
        *first, last = (f"({ALTERNATIVES[w].text})" for w in self.ways)
        body = last
        for x in reversed(first):
            body = f"{x} <|>\n    ({body})"
        return (
            f"@[logic] def {self.name} : N :=\n  {'; '.join(f'let {x} : N := free' for x in ('need', *self.unknowns))}\n  {body}\n"
            f"#logic_graph {self.name} public need\n#logic_neg_table {self.name} rules [guardAtom, letFree, guardsClash, alternatives, parity, freeN]\n"
        )

    def truth(self, need: int, value: int | None) -> bool:
        found = set().union(*(ALTERNATIVES[w].values(need) for w in self.ways))
        return bool(found) if value is None else value in found


def orders(ways: str) -> list[str]:
    return ["".join(p) for p in itertools.permutations(ways)]


QUERIES = [
    *(Query("easy", w, ((2, None), (8, None), (15, None), (25, None), (2, 6), (2, 3), (2, 12), (2, 51))) for u in "MGH" for w in orders("AB" + u)),
    *(Query("hard", w, ((10, None), (7, None), (10, 2), (10, 41))) for u in "MGH" for w in orders("E" + u)),
    *(Query("hard", w, ((8, None), (10, None), (8, 13), (8, 41))) for u in "MGH" for w in orders("S" + u)),
    *(Query("stops", w, ((2, None), (4, None), (2, 6))) for w in orders("TAM")),
    *(Query("two", w, ((2, None), (4, None), (2, 6), (2, 51))) for w in orders("AMH")),
    *(Query("none", w, ((2, None), (30, None), (2, 6))) for w in ("MH", "GG")),
    Query("nine", "ABABABABM", ((2, None), (25, None), (2, 6))),
]
LATE = [
    *(Query("knapsack", w, ((2, None), (4, None), (2, 6))) for w in orders("KAM")),
    # Each alternative of these can be settled, one by the search and the other by the table.
    *(Query("shared", w, ((2, None), (25, None), (2, 51))) for w in orders("TM")),
]


def held(queries: list[Query]) -> list[Any]:
    out = []
    for q in queries:
        run = M178A.RUN.format(q.name)
        for need, value in q.asked:
            ask = f"replyAny (Request.any ({q.name}.input {need}))" if value is None else f"reply (Request.value ({q.name}.input {need}) (.ofNat {value}))"
            key = f"{q.ways}({need})" + ("" if value is None else f" {value}")
            out.append(Request(q.group, key, f"{q.name}.{ask} {run}", ("open M190.Held Cleap.Bridge.NegTable",), "HeldUnread", q.name, (need,), q.truth(need, value)))
    return out


def asked_of(queries: list[Query]) -> dict[tuple[str, str], tuple[Query, int, int | None]]:
    return {(q.group, f"{q.ways}({n})" + ("" if v is None else f" {v}")): (q, n, v) for q in queries for n, v in q.asked}


class Everything:
    """What `M179.timed` takes a request from."""

    def __init__(self, request: Any) -> None:
        self.request = request


def timed(out: Path, repeat: int, queries: list[Query]) -> None:
    out.mkdir(parents=True, exist_ok=True)
    M179.everything = lambda: [Everything(r) for r in held(queries)]
    M179.timed(out, repeat)


def make() -> None:
    head = "import Cleap.Bridge.AddRefRec\nimport Cleap.Bridge.M190Find\n\n/-! The queries of step M190, written by `measure.py`. -/\n\nopen Cleap.Std (N)\nopen Cleap.Bridge Cleap.Bridge.NegTable\n\nnamespace M190.Held\n\n"
    (HERE / "HeldUnread.lean").write_text(head + "\n".join(q.lean for q in [*QUERIES, *LATE]) + "\nend M190.Held\n")


def asked(out: Path) -> None:
    rs = list(M170A.requests().items())
    jobs = M170A.JOBS

    def one(k: int) -> list[dict[str, Any]]:
        part = rs[k::jobs]
        body = "".join(r.at_place([f"m143_time {M143.quoted(f'{w}|{key}')} {WAYS[w]} {r.term}" for w in ("before", "now")]) for key, r in part)
        got = {r["key"]: r for r in M143.rows(M170A.lean(out, f"asked-{k}", [r.module for _, r in part], body), "TIME")}
        assert len(got) == 2 * len(part), f"asked-{k}: see its log"
        return [{"key": key, "side": w, "text": got[f"{w}|{key}"]["said"][0]["text"], "beats": got[f"{w}|{key}"]["beats"]} for key, _ in part for w in ("before", "now")]

    with ThreadPoolExecutor(jobs) as pool:
        M143.write(out / "asked.jsonl", [r for part in pool.map(one, range(jobs)) for r in part])


def parts(out: Path) -> None:
    text = {(r["set"], r["request"]): r["text"] for r in M143.load(out / "time-0.jsonl") if r["way"] == "now"}
    rs = [r for r in held(QUERIES) if r.group not in ("none", "nine") and not by_search(text[r.group, r.key])][::4]
    body = "".join(r.at_place([f"parts {M143.quoted(f'{r.group}|{r.key}')} {r.term}"]) for r in [rs[0], *rs])
    M143.write(out / "parts.jsonl", M143.rows(M170A.lean(out, "parts", ["Parts", *(r.module for r in rs)], body), "PARTS")[1:])


# A reply, read from its text as a person reads it


def right(q: Query, need: int, value: int | None, text: str) -> bool:
    """Whether a reply of the search is right about the query, with each number under the name and the alternative that the text gives to it."""
    k = len(q.ways)
    first, *rest = text.splitlines()
    ways = [w and dataclasses.replace(w, names=q.unknowns) for x in q.ways for w in [ALTERNATIVES[x].way]]
    if m := re.fullmatch(r"has a result: (\d+), by alternative (\d+) of (\d+), with (.*)", first):
        w, r = ways[int(m[2]) - 1], int(m[1])
        v = {n: int(y) for n, y in (p.split(" = ") for p in re.split(r", | and ", m[4]))}
        return m[3] == str(k) and w is not None and value in (None, r) and set(v) == set(w.names) and all(g((need,), v) for g in w.guards) and w.result((need,), v) == r
    assert first == "undecided by the fast search:", first
    parts: list[tuple[str, list[str]]] = []
    for line in rest:
        if m := re.match(rf"alternative (\d+) of {k}(?:, since these| has no result, since| hasn't this value, since)? ?(.*)", line):
            assert int(m[1]) == len(parts) + 1, line
            parts.append((line, []))
        else:
            parts[-1][1].append(line)

    def told(w: Any, head: str, lines: list[str]) -> bool:
        if "is open" in head:
            return (w is None) == ("it isn't a plain list" in head) and not lines
        return w is not None and M179.conflict_right(M179.Asked(None, (w,), (need,), -1 if value is None else value, False), w, lines)

    return len(parts) == k and all(told(w, *p) for w, p in zip(ways, parts, strict=True))


# The tables


def times(out: Path, name: str, queries: list[Query]) -> None:
    ASKED = asked_of(queries)
    place = out / "late" if name == "late" else out
    runs = [r for p in sorted(place.glob("time-*.jsonl")) for r in M143.load(p)] or M143.load(out / f"{name}.jsonl")
    by: dict[tuple[str, str], dict[str, list[dict[str, Any]]]] = defaultdict(lambda: defaultdict(list))
    for r in runs:
        by[r["set"], r["request"]][r["way"]].append(r)
    for k, ws in by.items():
        assert all(len({x["text"] for x in xs}) == 1 for xs in ws.values()), f"two texts: {k}"
    text = {k: {w: xs[0]["text"] for w, xs in ws.items()} for k, ws in by.items()}
    mid = {k: {w: (statistics.median(x["us"] for x in xs) / 1000, statistics.median(x["beats"] for x in xs)) for w, xs in ws.items()} for k, ws in by.items()}
    assert by.keys() == ASKED.keys()
    faults: list[tuple[Any, ...]] = []
    fast = 0
    state: dict[tuple[str, str], tuple[str, str]] = {}
    for key, (q, need, value) in ASKED.items():
        truth = "yes" if q.truth(need, value) else "no"
        was, now = (spoken(text[key][w]) for w in ("before", "now"))
        if was not in ("open", truth) or now not in ("open", truth) or (was != "open" and now == "open"):
            faults.append((key, truth, was, now))
        if q.group in ("none", "nine") and text[key]["now"] != text[key]["before"]:
            faults.append((key, "another text"))
        if said := text[key]["now"].split("asked the query's table")[0].strip():
            fast += 1
            if not right(q, need, value, said):
                faults.append((key, said))
        state[key] = (was, now if now == "open" else f"{now}, {'search' if by_search(text[key]['now']) else 'table'}")
    print(f"## {'Added after the freeze' if name == 'late' else 'Queries with an alternative that isn' + chr(39) + 't read'}: {len(by)} requests, medians of {len({r['repeat'] for r in runs})}\n")
    print(f"wrong, lost or with a wrong text: {len(faults)} {faults or ''}\ntexts of the search read and right: {fast if not faults else 'see above'}")
    print("\nbefore to now: " + "; ".join(f"{a} to {b}: {n}" for (a, b), n in sorted(Counter(state.values()).items())))
    print(f"\nset | requests | true | answered: before | now | s: {' | '.join(WAYS)} | kilo-heartbeats: before | now")
    for group in [*dict.fromkeys(g for g, _ in by), "all"]:
        keys = [k for k in by if group in (k[0], "all")]
        done = [sum(state[k][j] != "open" for k in keys) for j in (0, 1)]
        seconds = " | ".join(f"{sum(mid[k][w][0] for k in keys) / 1000:.1f}" for w in WAYS)
        beats = " | ".join(f"{sum(mid[k][w][1] for k in keys):.0f}" for w in ("before", "now"))
        print(f"{group} | {len(keys)} | {sum(ASKED[k][0].truth(*ASKED[k][1:]) for k in keys)} | {done[0]} | {done[1]} | {seconds} | {beats}")

    print("\nwhat it costs, by the end now: requests; ms before, now, before again (medians over requests); the most lost")
    for end in sorted({s[1] for s in state.values()}):
        keys = [k for k in by if state[k][1] == end and k[0] not in ("none", "nine")]
        if keys:
            lost = max(keys, key=lambda k: mid[k]["now"][0] - mid[k]["before"][0])
            print(
                f"  {end}: {len(keys)}; {', '.join(f'{statistics.median(mid[k][w][0] for k in keys):.0f}' for w in WAYS)}; {mid[lost]['now'][0] - mid[lost]['before'][0]:.0f} ms, {lost[0]} {lost[1]}"
            )

    print("\norders of the same alternatives: requests with the same end now in all orders, and those with more than one")
    sets: dict[tuple[str, int, int | None], dict[str, tuple[str, str]]] = defaultdict(dict)
    for key, (q, need, value) in ASKED.items():
        if q.group not in ("none", "nine"):
            sets["".join(sorted(q.ways)), need, value][q.ways] = state[key]
    for j, what in enumerate(("before", "now")):
        mixed = {k: {w: s[j] for w, s in v.items()} for k, v in sets.items() if len({s[j].split(",")[0] for s in v.values()}) > 1}
        print(f"  {what}: {len(sets) - len(mixed)} the same; {mixed or 'none differ'}")

    slower = sorted(((mid[k]["now"][0] - mid[k]["before"][0], k) for k in by), reverse=True)
    print(f"\nmore than {SLOWER} ms slower: " + ("; ".join(f"{s} {k} {d:.0f} ms" for d, (s, k) in slower if d > SLOWER) or "none"))
    noise = max(by, key=lambda k: abs(mid[k]["before again"][0] - mid[k]["before"][0]))
    print(f"the largest difference of the command from itself: {abs(mid[noise]['before again'][0] - mid[noise]['before'][0]):.0f} ms, {noise[0]} {noise[1]}")
    print("\neach request: truth; before, now; ms before, now, before again; kilo-heartbeats before, now")
    for k, v in mid.items():
        q, need, value = ASKED[k]
        print(f"  {k[0]} {k[1]}: {'yes' if q.truth(need, value) else 'no'}; {state[k][0]}, {state[k][1]}; {', '.join(f'{v[w][0]:.0f}' for w in WAYS)}; {v['before'][1]:.0f}, {v['now'][1]:.0f}")


def recorded(out: Path) -> None:
    def words(r: dict[str, Any]) -> Any:
        """An error begins with the command's name."""
        return r["text"] if "text" in r else [(m["error"], m["text"].replace("#m190_find", "#logic_neg_find")) for m in r["said"]]

    for name, what in (("asked", "Steps M170's and M174's requests"), ("sweep", "Step M143A's recorded requests")):
        by: dict[str, dict[str, dict[str, Any]]] = defaultdict(dict)
        for r in M143.load(out / f"{name}.jsonl"):
            by[r["key"]][r["side"]] = r
        other = [k for k, v in by.items() if words(v["before"]) != words(v["now"])]
        beats = [sum(v[w]["beats"] for v in by.values()) for w in ("before", "now")]
        print(f"\n## {what}\n\n{len(by)} requests, {len(other)} with another text; heartbeats {100 * (beats[1] / beats[0] - 1):+.1f}%")
        for k in other:
            a, b = (v if isinstance(v := words(by[k][w]), str) else "\n".join(t for _, t in v) for w in ("before", "now"))
            print(f"  {k}: {spoken(a)}, now {spoken(b)} ({'search' if by_search(b) else 'table'}); kilo-heartbeats {by[k]['before']['beats']}, {by[k]['now']['beats']}")


def pack(out: Path) -> None:
    data = HERE / "data"
    data.mkdir(exist_ok=True)
    texts = {name: (out / f"{name}.jsonl").read_bytes() for name in ("asked", "sweep", "parts")}
    for name, place in (("time", out), ("late", out / "late")):
        texts[name] = b"".join(p.read_bytes() for p in sorted(place.glob("time-*.jsonl")))
    for name, text in texts.items():
        (data / f"{name}.jsonl.xz").write_bytes(lzma.compress(text, preset=9 | lzma.PRESET_EXTREME))


def parted(out: Path) -> None:
    rs = M143.load(out / "parts.jsonl")
    print(f"\n## Where the time goes when the table is asked in the end\n\n{len(rs)} requests, medians in ms")
    for part, what in (
        ("read", "read as the command does"),
        ("again", "read again, for the alternatives"),
        ("search", "the searches"),
        ("check", "the kernel checks what is told"),
        ("table", "the table"),
    ):
        xs = [r[part] / 1000 for r in rs]
        print(f"  {what}: {statistics.median(xs):.0f}, at most {max(xs):.0f}")


def tables(out: Path) -> None:
    times(out, "time", QUERIES)
    print()
    times(out, "late", LATE)
    parted(out)
    recorded(out)


def main(args: list[str]) -> None:
    match args:
        case ["make"]:
            make()
        case [("asked" | "sweep" | "parts" | "pack" | "tables") as what, directory]:
            Path(directory).mkdir(parents=True, exist_ok=True)
            {"asked": asked, "parts": parts, "sweep": M170A.sweep, "pack": pack, "tables": tables}[what](Path(directory).resolve())
        case ["time", directory, repeat]:
            timed(Path(directory).resolve(), int(repeat), QUERIES)
        case ["late", directory, repeat]:
            timed(Path(directory).resolve() / "late", int(repeat), LATE)
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
