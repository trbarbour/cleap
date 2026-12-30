#!/usr/bin/env python3
"""Step M198: what `#logic_neg_find (changing := x)` leaves open, as intervals with their reasons. PROTOCOL.md has the rules.

    python3 scripts/m198/measure.py ask DIR         # every request, with counters; JOBS processes, four unless it is set
    python3 scripts/m198/measure.py time DIR        # the hard desks at (8, 4), one process, three repeats
    python3 scripts/m198/measure.py pack DIR        # the records, compressed, into data/
    python3 scripts/m198/measure.py tables DIR      # judges without Lean; DIR may be scripts/m198/data

First `lake build` here. A file that is finished isn't asked again."""

from __future__ import annotations

import importlib.util
import json
import lzma
import os
import statistics
import subprocess
import sys
from collections import Counter, defaultdict
from collections.abc import Callable, Iterator
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
JOBS = int(os.environ.get("JOBS", "4"))
FAR = 160
"""No guard of any request changes beyond this number of an input."""
SMALL = "command,steps4,bits4,rounds1"
HEAD = "import Trial\nopen Cleap.Std\nopen Cleap.Bridge Cleap.Bridge.NegTable\nset_option maxRecDepth 100000\n"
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


M180, M188, M189, M189A, M194 = step("m180", "run"), step("m188", "run"), step("m189", "queries"), step("m189a", "measure"), step("m194", "measure")
FIRST, SECOND = M194.ALLOWED["first"], M194.ALLOWED["second"]
ALLOWED: dict[str, dict[str, dict[str, int]]] = {
    "command": {"first": FIRST, "second": SECOND},
    "steps4": {"first": {**FIRST, "steps": 4}, "second": SECOND},
    "bits4": {"first": {**FIRST, "table": 4}, "second": {**SECOND, "table": 4}},
    "rounds1": {"first": {**FIRST, "rounds": 1, "divisions": 0}, "second": {**SECOND, "rounds": 1}},
}


@dataclass(frozen=True)
class Request:
    group: str
    query: str
    key: str
    declared: str
    lean: str
    names: tuple[str, ...]
    today: Point
    value: int | None
    truths: tuple[Ways, ...]
    settings: str


def small() -> Iterator[Request]:
    for a in M180.asks():
        assert a.settled
        yield Request("any", a.key.split()[0], f"any {a.group} {a.key}", a.declared, a.lean, a.names, a.today, None, (a.ways,), SMALL)
    declared: dict[str, str] = {}
    for i, a in enumerate(M188.asks()):
        assert a.settled
        if a.declared:
            declared[a.name] = a.declared
        if i % 4 == 0:
            yield Request("value", a.name, f"value {a.group} {a.key}", declared.get(a.name, ""), a.lean(a.today), a.inputs, a.today, a.value, (a.ways,), SMALL)


def hard() -> Iterator[Request]:
    def alone(holds: bool) -> Ways:
        return lambda p: frozenset({0} if holds and p[0] <= 5 and p[1] >= 2 else ())

    numbers = M189A.wanted()
    for d in M189.desks():
        for p in M189.POINTS:
            yield Request("choice", f"{d.name}", f"choice {d.name} {p}", d.declared(), d.asked(p), ("need", "cap"), p, None, tuple(d.truths()), "command")
    for d in M189.desks():
        ends = {"yes": (True,), "no": (False,), "open": (True, False)}[d.end]
        for p in M189A.POINTS:
            yield Request("alone", f"alone {d.name}", f"alone {d.name} {p}", M189A.declared(d), f"({M189A.request(d, p, None)})", ("need", "cap"), p, None, tuple(map(alone, ends)), "command")
    for d in M189.desks():
        ends = {"yes": (True,), "no": (False,), "open": (True, False)}[d.end]
        m, brought = numbers[d.name]
        # That the hard guards hold doesn't say that this number is a result, unless the command brought it.
        yield Request("one", f"one {d.name}", f"one {d.name} {M189A.POINTS[0]} = {m}", M189A.declared(d), f"({M189A.request(d, M189A.POINTS[0], m)})", ("need", "cap"), M189A.POINTS[0], m, tuple(map(alone, (True,) if brought and d.end == "yes" else ends if d.end == "no" else (True, False))), "command")


def requests() -> list[Request]:
    out = [*small(), *hard()]
    assert len({r.key for r in out}) == len(out)
    return out


# The runs


def lean(out: Path, name: str, some: list[Request], mode: str, turn: int) -> list[Record]:
    path = out / f"{name}.lean"
    done = path.with_suffix(".done")
    if done.exists():
        return [json.loads(x) for x in done.read_text().splitlines()]
    text, seen = HEAD, set[str]()
    for r in some:
        text += ("" if r.declared in seen else r.declared) + f'm198 "{r.key}" {len(r.names)} "{r.settings}" {mode} {turn} {r.lean}\n'
        seen.add(r.declared)
    path.write_text(text)
    ran = subprocess.run(["lake", "env", "lean", "-Dbackward.match.sparseCases=false", str(path)], cwd=HERE, capture_output=True, text=True, check=False)
    path.with_suffix(".log").write_text(ran.stdout + ran.stderr)
    got = [json.loads(x.removeprefix("M198\t")) for x in ran.stdout.splitlines() if x.startswith("M198\t")]
    if ran.returncode or len(got) != sum(len(r.names) * len(r.settings.split(",")) for r in some):
        sys.exit(f"{path}: {(ran.stdout + ran.stderr)[-3000:]}")
    done.write_text("".join(json.dumps(r, ensure_ascii=False) + "\n" for r in got))
    return got


def chunks(rs: list[Request], size: int) -> list[list[Request]]:
    """Those of one declaration stay together, and no file declares a name twice."""
    out: list[list[Request]] = []
    for r in rs:
        fresh = not out or r.query != out[-1][-1].query
        if fresh and (not out or len(out[-1]) >= size or r.group != out[-1][-1].group):
            out.append([])
        out[-1].append(r)
    return out


def ask(out: Path) -> None:
    rs = requests()
    parts = [*chunks([r for r in rs if r.group in ("any", "value")], 40), *chunks([r for r in rs if r.group not in ("any", "value")], 8)]
    order = sorted(range(len(parts)), key=lambda k: parts[k][0].settings == SMALL)
    with ThreadPoolExecutor(JOBS) as pool:
        got = dict(zip(order, pool.map(lambda k: lean(out, f"ask{k:03}", parts[k], "trace", 0), order), strict=True))
    (out / "asked.jsonl").write_text("".join(json.dumps(r, ensure_ascii=False) + "\n" for k in range(len(parts)) for r in got[k]))
    print(f"{len(rs)} requests, {sum(map(len, got.values()))} records")


def timed(out: Path) -> None:
    rs = [r for r in hard() if r.today == M189.POINTS[0]]
    for k in range(3):
        got = [r for j, part in enumerate(chunks(rs, 40)) for r in lean(out, f"time{k}-{j}", part, "time", k)]
        (out / f"time-{k}.jsonl").write_text("".join(json.dumps(r, ensure_ascii=False) + "\n" for r in got))


NAMES = ("asked", "time-0", "time-1", "time-2")


def pack(out: Path) -> None:
    (HERE / "data").mkdir(exist_ok=True)
    for name in NAMES:
        (HERE / "data" / f"{name}.jsonl.xz").write_bytes(lzma.compress((out / f"{name}.jsonl").read_bytes(), preset=9 | lzma.PRESET_EXTREME))


def records(directory: Path, name: str) -> list[Record]:
    plain = directory / f"{name}.jsonl"
    text = plain.read_text() if plain.exists() else lzma.decompress((directory / f"{name}.jsonl.xz").read_bytes()).decode()
    return [json.loads(x) for x in text.splitlines()]


# Judging, without Lean


@dataclass(frozen=True)
class Count:
    """One input and one direction: which alternatives have a result at each number, by counting."""

    today: int
    up: bool
    at: tuple[frozenset[int], ...]

    def numbers(self, first: int, before: int | None) -> range:
        """From `first` on in this direction, up to the last one nearer than `before`."""
        return range(first, FAR + 1 if before is None else before) if self.up else range(first, -1 if before is None else before, -1)

    def has(self, w: int, numbers: range) -> bool:
        return any(w in self.at[m] for m in numbers)

    def next(self, n: int) -> int:
        return n + 1 if self.up else n - 1

    def reached(self, distance: int | None) -> int:
        """The last number of a question."""
        return (FAR if self.up else 0) if distance is None else self.today + distance if self.up else max(0, self.today - distance)


def count(r: Request, place: int, up: bool, ways: Ways) -> Count:
    return Count(r.today[place], up, tuple(ways((*r.today[:place], n, *r.today[place + 1 :])) for n in range(FAR + 1)))


def gaps(d: Record, c: Count) -> list[tuple[int, int, int | None]]:
    """What the exclusions leave open, computed here once more."""
    n = d["plan"] and d["plan"][0]
    out = []
    for w, low in enumerate(d["lows"]):
        first = None if low == "all" else c.next(c.today) if low == "unknown" else low
        if first is not None and first >= 0 and (n is None or (first < n if c.up else first > n)):
            out.append((w, first, n))
    return out


def interval(d: Record, c: Count) -> list[str]:
    """What is wrong about the exclusions, the number that is enough, and the gaps."""
    bad = []
    for w, low in enumerate(d["lows"]):
        if low != "unknown" and c.has(w, c.numbers(c.today, None if low == "all" else low)):
            bad.append(f"alternative {w} isn't excluded before {low}")
    n = None
    if d["plan"]:
        n, w = d["plan"]
        if w not in c.at[n] or n == c.today or (n > c.today) != c.up:
            bad.append(f"{n} isn't enough")
    shown = [(o["way"], o["first"], o["before"]) for o in d["open_"]]
    if shown != gaps(d, c):
        bad.append(f"the gaps are {gaps(d, c)}")
    found = next((m for m in c.numbers(c.next(c.today), None) if c.at[m]), None)
    if found is not None and found != n:
        if n is not None and (found > n) == c.up:
            bad.append("the nearest number is further")
        for w in c.at[found]:
            if not any(w == v and found in c.numbers(first, before) for v, first, before in shown):
                bad.append(f"{found} by alternative {w} is in no gap")
    if not any(c.has(w, c.numbers(first, before)) for w, first, before in shown) and found != n:
        bad.append("no gap has a number, and it isn't the nearest")
    return bad


def questions(d: Record, c: Count) -> list[str]:
    """What is wrong about the questions, and about the one that is named as the reason of a gap."""
    bad = []
    for w, asked in enumerate(d["asked"]):
        for q in asked:
            if q["end"] == "no" and c.has(w, c.numbers(c.today, c.next(c.reached(q["range"])))):
                bad.append(f"alternative {w} has a number up to {q['range']}")
            if q["end"] == "yes" and (w not in c.at[c.today + q["at"] if c.up else c.today - q["at"]] or (q["range"] is not None and q["at"] > q["range"])):
                bad.append(f"alternative {w} has nothing at {q['at']}")
    for o in d["open_"]:
        why = o["why"]
        if why["kind"] != "asked":
            bad.append(f"the reason is {why}")
            continue
        far = c.reached(why["range"])
        # Where even today's number wasn't excluded, the question may have been about that one alone.
        if (far < o["first"]) == c.up and far != o["first"] and not (d["lows"][o["way"]] == "unknown" and why["range"] == 0):
            bad.append(f"the question up to {far} doesn't reach {o['first']}")
        if not any(q["end"] == "stopped" and q["range"] == why["range"] and q["says"] == why["says"] for q in d["asked"][o["way"]]):
            bad.append("no such question stopped")
    return bad


def spent(name: str, search: Record, allowed: dict[str, int]) -> bool:
    """Whether the counters stand at this limit, though the search doesn't name it: the last fact or division that was allowed, and no other was wanted. No counter can tell then."""
    halves = search["halves"]
    return {"divisions": halves[-1]["divisionsLeft"] == 0, "facts": max(h["facts"] for h in halves) >= allowed["facts"], "rounds": not all(h["rounds"] for h in halves), "steps": halves[-1]["steps"] >= allowed["steps"]}.get(name, False)


def stop(q: Record, setting: str) -> tuple[list[str], str, int, int]:
    """A stopped question against the counters: what is wrong, how it ended, and how many wrong lists were made and noticed."""
    M194.ALLOWED = ALLOWED[setting]
    says, trace = q["says"], q["trace"]
    bad, how = [f"first: {x}" for x in M194.against("first", trace["first"], says["first"])], M194.seen(trace["first"])
    sides = [("first", trace["first"], says["first"])]
    if isinstance(says["second"], str):
        end = f"no second search: {says['second']}"
        if says["second"] != how:
            bad.append(f"no second search because of {says['second']}, but {how}")
    else:
        end = "both searches stopped"
        sides.append(("second", trace["second"], says["second"]))
        bad += [f"second: {x}" for x in M194.against("second", trace["second"], says["second"])]
        if how != "made":
            bad.append(f"a second search, but {how}")
    made = caught = 0
    for which, search, said in sides:
        # The lists of the search with counters are changed too, so that only the counters can notice.
        for name in dict.fromkeys(b[0] for b in said):
            # The last allowed step may have been made without another one being wanted, so without its name a list with other limits still fits.
            if name == "table" or (name == "steps" and len(said) == 1):
                made += 1
                caught += bool(M194.against(which, changed(search, lambda bs, x=name: [b for b in bs if b[0] != x]), [b for b in said if b[0] != name]))
        for name in ("steps", "divisions", "table", "facts", "rounds"):
            if name not in {b[0] for b in said} and not spent(name, search, ALLOWED[setting][which]):
                extra = [name, None] if name == "table" else [name]
                other = changed(search, lambda bs: bs)
                other["halves"][-1]["barriers"].append(extra)
                made += 1
                caught += bool(M194.against(which, other, [b for h in other["halves"] for b in h["barriers"]]))
    return bad, end, made, caught


def changed(search: Record, f: Callable[[list[Any]], list[Any]]) -> Record:
    return {**search, "halves": [{**h, "barriers": list(f(h["barriers"]))} for h in search["halves"]]}


NOTHING = "no number helps while the other inputs stay as they are"
LIMIT = "the fast search reached one of its own limits"


def meet(d: Record, c: Count) -> int | str:
    """The bound for all alternatives together."""
    if "unknown" in d["lows"]:
        return "unknown"
    ns = [x for x in d["lows"] if x != "all"]
    return (min(ns) if c.up else max(ns)) if ns else "all"


def command(d: Record, c: Count, ways: int, any_: bool, *, ours: bool, named: bool) -> str | None:
    """One direction in the command's words, or in ours without what is in the brackets. A query without a choice has words of its own, without a number that is only enough."""
    word = "more" if c.up else "less"
    alone = ways == 1 and (any_ or not named)
    low, plan = meet(d, c), d["plan"]
    if not ours:
        # The command calls a direction open where nothing was excluded, also if no other number is left (0, or the next one is enough).
        left = {o["way"] for o in d["open_"]} | {w for w, x in enumerate(d["lows"]) if x == "unknown"}
        d = {**d, "open_": [{"way": w} for w in sorted(left)]}
    by = lambda n: f"{abs(n - c.today)} {word}"  # noqa: E731
    way = lambda w: "" if alone else f", by alternative {w + 1} of {ways}"  # noqa: E731
    if plan and not d["open_"]:
        return f"exactly {by(plan[0])} is enough ({plan[0]}){way(plan[1])}"
    if not plan and not d["open_"]:
        return None
    since = " and ".join(f"{'it' if ours and ways == 1 else f'alternative {o['way'] + 1} of {ways}'} is open ({LIMIT})" for o in d["open_"])
    since = LIMIT if ways == 1 and not ours and (any_ or not named) else since
    needed = None if isinstance(low, str) else f"at least {by(low)} is needed ({low}), and "
    if plan and (ours or not (ways == 1 and any_)):
        return f"{by(plan[0])} is enough ({plan[0]}){way(plan[1])}; {needed or ''}whether a smaller change is enough is undecided, since {since}"
    return f"{needed}whether that is enough is undecided, since {since}" if needed else f"whether {word} helps is undecided, since {since}"


def line(r: Request, name: str, up: tuple[Record, Count], less: tuple[Record, Count], *, ours: bool) -> str:
    ways = len(up[0]["lows"])
    # For one number the command names even a single alternative where a number is only enough.
    named = not ours and any(d["plan"] and (d["open_"] or "unknown" in d["lows"]) for d, _ in (up, less))
    a, b = (command(d, c, ways, r.value is None, ours=ours, named=named) for d, c in (up, less))
    both = f"whether another number helps is undecided, since {LIMIT}"
    said = both if not ours and ways == 1 and a == f"whether more helps is undecided, since {LIMIT}" and b == f"whether less helps is undecided, since {LIMIT}" else "; ".join(x for x in (a, b) if x) or NOTHING
    return f"{name}{'' if r.value is None else f', for the result {r.value}'}: {said}"


def bare(said: str, ways: int) -> str:
    """Our line without the numbers and reasons of a gap."""
    out, rest = "", said
    while (k := rest.find(" is open ")) >= 0:
        start = rest.index("(", k)
        depth, end = 0, start
        while True:
            depth += {"(": 1, ")": -1}.get(rest[end], 0)
            end += 1
            if depth == 0:
                break
        out, rest = out + rest[:k] + f" is open ({LIMIT})", rest[end:]
    return out + rest


def tables(out: Path) -> None:
    rs = {r.key: r for r in requests()}
    got = records(out, "asked")
    assert len(got) == sum(len(r.names) * len(r.settings.split(",")) for r in rs.values())
    wrong: list[str] = []
    fits: dict[tuple[str, int | None], list[Ways]] = {}
    seen: dict[tuple[str, str], Counter[str]] = defaultdict(Counter)
    ends, lost = Counter[str](), Counter[str]()
    examples: dict[str, list[str]] = defaultdict(list)
    sharper: dict[str, list[str]] = defaultdict(list)
    different: list[str] = []
    made = caught = furthers = noticed = stops = asked = twice = 0
    for x in got:
        r = rs[x["key"]]
        where = (r.group, x["setting"])
        seen[where][f"plain {x['said']}"] += 1
        label = f"{r.key}, {x['name']}, {x['setting']}"
        if x["said"] != "no":
            continue
        place = r.names.index(x["name"])
        assert x["today"] == r.today[place], label
        truths = fits.setdefault((r.query, r.value), list(r.truths))
        good, why = [], []
        for ways in truths:
            sides = {k: count(r, place, k == "up", ways) for k in ("up", "less")}
            bad = [f"{k}: {b}" for k, c in sides.items() for b in ([x[k]["lost"]] if "lost" in x[k] else interval(x[k], c) + questions(x[k], c))]
            if bad:
                why += bad
            else:
                good.append(ways)
        if not good:
            wrong += [f"{label}: {b}" for b in why]
            continue
        fits[r.query, r.value] = good
        pairs = {k: (x[k], count(r, place, k == "up", good[0])) for k in ("up", "less")}
        for k, (d, c) in pairs.items():
            assert d["open_"] or meet(d, c) in ("unknown", "all") or meet(d, c) == d["plan"][0], label
            kind = ("enough" if d["plan"] else "bound" if meet(d, c) != "unknown" else "nothing known") if d["open_"] else "complete"
            seen[where][kind] += 1
            if not d["open_"] and "unknown" in d["lows"]:
                sharper[f"{r.group}, {x['setting']}"].append(f"{label} {k}")
            if d["open_"]:
                seen[where]["open alternatives"] += len(d["open_"])
                reasons = {json.dumps([sorted({b[0] for b in o["why"]["says"]["first"]}), o["why"]["says"]["second"] if isinstance(o["why"]["says"]["second"], str) else sorted({b[0] for b in o["why"]["says"]["second"]})]) for o in d["open_"]}
                seen[where]["alternatives with different reasons"] += len(reasons) > 1
                seen[where]["a gap that its last question doesn't cover"] += any(o["why"]["range"] is not None and c.next(c.reached(o["why"]["range"])) in c.numbers(o["first"], o["before"]) for o in d["open_"])
                seen[where]["a second search ran in a gap"] += any(not isinstance(o["why"]["says"]["second"], str) for o in d["open_"])
                if d["plan"] and len(d["lows"]) == 1 and r.value is None:
                    lost[r.group] += 1
                    examples[f"{r.group}, {x['setting']}: a number that the command leaves out"].append(f"{label} {k}: {d['plan'][0]}")
            for qs in d["asked"]:
                asked += len(qs)
                ranges = [q["range"] for q in qs if q["end"] == "stopped"]
                twice += len(ranges) - len(set(ranges))
                for q in qs:
                    if q["end"] == "stopped":
                        stops += 1
                        bad, end, m, n = stop(q, x["setting"])
                        wrong += [f"{label}, {k}, up to {q['range']}: {b}" for b in bad]
                        ends[end] += 1
                        made, caught = made + m, caught + n
            # An exclusion that goes one number too far.
            if len(good) == 1:
                for w, low in enumerate(d["lows"]):
                    if isinstance(low, int) and w in c.at[low]:
                        furthers += 1
                        noticed += bool(interval({**d, "lows": [*d["lows"][:w], c.next(low), *d["lows"][w + 1 :]]}, c))
                for j, o in enumerate(d["open_"]):
                    furthers += 1
                    noticed += bool(interval({**d, "open_": [*d["open_"][:j], {**o, "first": c.next(o["first"])}, *d["open_"][j + 1 :]]}, c))
        lines = {s: x[s].splitlines()[-2] for s in ("command", "ours")}
        if line(r, x["name"], pairs["up"], pairs["less"], ours=False) != lines["command"]:
            different.append(f"{label}\n    {lines['command']}\n    {line(r, x['name'], pairs['up'], pairs['less'], ours=False)}")
        if line(r, x["name"], pairs["up"], pairs["less"], ours=True) != bare(lines["ours"], x["ways"]):
            wrong.append(f"{label}: our words: {lines['ours']}")
        if x["command"].splitlines()[:-2] != x["ours"].splitlines()[:-2]:
            wrong.append(f"{label}: another plain reply")
        whole = not any(d["open_"] or "unknown" in d["lows"] for d, _ in pairs.values())
        seen[where]["lines that are complete"] += whole
        seen[where]["the same line"] += lines["command"] == lines["ours"]
        if whole != (lines["command"] == lines["ours"]):
            wrong.append(f"{label}: {lines}")
    print(f"## {len(got)} lines\n")
    for (g, s), n in seen.items():
        print(f"{g}, {s}: " + ", ".join(f"{k} {v}" for k, v in n.items()))
    print(f"\n{asked} questions, {stops} stopped ({twice} of them asked again in the same words, and stopped again): {dict(ends)}\nwrong lists of limits: {made}, noticed {caught}; wrong intervals: {furthers}, noticed {noticed}")
    print(f"directions where the command leaves out a number that it found: {dict(lost)}")
    for k, xs in examples.items():
        print(f"  {k}: {len(xs)}, first {xs[:6]}")
    print("complete here and undecided for the command, since no number is left between today's and the one that is enough, or below 0:")
    for k, xs in sharper.items():
        print(f"  {k}: {len(xs)}, first {xs[:4]}")
    print(f"\nthe command's line isn't the one from the intervals: {len(different)}" + "".join(f"\n  {x}" for x in different[:10]))
    print(f"wrong: {len(wrong)}" + "".join(f"\n  {x}" for x in wrong[:30]))
    times(out)
    if wrong or noticed != furthers:
        sys.exit("STOP")


def times(out: Path) -> None:
    if not list(out.glob("time-*")):
        return
    us: dict[tuple[str, str], list[list[int]]] = defaultdict(list)
    for k in range(3):
        for r in records(out, f"time-{k}"):
            if r["said"] == "no":
                us[r["key"], r["name"]].append(r["us"])
    ms = {t: [statistics.median(x[i] for x in xs) / 1000 for i in (0, 1)] for t, xs in us.items()}
    print(f"\n## Times, medians of three, ms\n\n{len(ms)} lines: the command's middle {statistics.median(a for a, _ in ms.values()):.0f}, all {sum(a for a, _ in ms.values()) / 1000:.1f} s; with intervals middle {statistics.median(b for _, b in ms.values()):.0f}, all {sum(b for _, b in ms.values()) / 1000:.1f} s")
    print("more than 100 ms slower: " + (", ".join(f"{k} {n} {a:.0f} -> {b:.0f}" for (k, n), (a, b) in sorted(ms.items()) if b - a > 100) or "none") + f"; more than 100 ms faster: {sum(a - b > 100 for a, b in ms.values())}")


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
