#!/usr/bin/env python3
"""Step M145: packs a run without loss, and prints its tables.

    summary.py pack DIR           # writes DIR/runs.jsonl and DIR/staged.tsv, then prints the tables
    summary.py read [DIR]         # prints the tables from the two files, here or in DIR

A line of runs.jsonl is a request with one side and one limit: `us` and `beats` have a number for each round, `said` the reply of each round, or one if they agree."""
import hashlib
import json
import re
import sys
from collections import Counter, defaultdict
from collections.abc import Callable, Iterable
from dataclasses import asdict, dataclass, field
from pathlib import Path
from statistics import median
from typing import TypedDict

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import ask  # noqa: E402

STARTS = {"has a result": "yes", "certified": "no", "excluded": "no", "no result": "no", "this value is excluded": "no", "unanswered": "open", "unattainable": "open"}
ASKED = "asked the query's table, as `#logic_neg_show` does, since "
SETTLED = ("yes", "no")
USUAL = ask.USUAL
QUARTER = USUAL // 4


class Cost(TypedDict):
    micros: int
    beats: int


class Side(TypedDict):
    side: str
    outcome: str
    clear: bool
    search: Cost
    claim: Cost
    kernel: Cost
    accepted: bool
    lines: int
    bits: int


class Parts(TypedDict):
    """As `Equal.lean` writes it."""

    read: Cost
    sides: list[Side]


@dataclass
class Command:
    """One request, side and limit."""

    group: str
    name: str
    side: str
    limit: int
    us: list[int] = field(default_factory=list)
    beats: list[int] = field(default_factory=list)
    said: list[str] = field(default_factory=list)
    """`verdict|way|hash of the text`. The way is `direct`, the reason for asking the table, or `-` for an error."""
    kb: int = 0
    """The memory in a process of its own."""

    @property
    def verdict(self) -> str:
        """The worst of the rounds: a request that is settled only sometimes isn't settled."""
        said = [s.split("|")[0] for s in self.said]
        return next((v for v in said if v not in SETTLED), said[0])

    @property
    def way(self) -> str:
        return self.said[0].split("|")[1]

    @property
    def outcome(self) -> str:
        if self.verdict in SETTLED:
            return "direct" if self.way == "direct" else "table"
        return self.verdict

    @property
    def ms(self) -> float:
        return median(self.us) / 1000


def told(text: str, error: bool) -> str:
    mark = hashlib.sha256(text.encode()).hexdigest()[:8]
    if error:
        return f"{'limit' if re.search('maximum number of heartbeats|maximum recursion depth', text) else 'error'}|-|{mark}"
    way = "direct"
    if text.startswith(ASKED):
        way, _, text = text.removeprefix(ASKED).partition(":\n")
    return f"{next(v for start, v in STARTS.items() if text.startswith(start))}|{way}|{mark}"


@dataclass
class Runs:
    commands: list[Command]
    parts: dict[str, Parts]
    """By `group|name`."""
    fast: dict[str, dict[str, Cost]]
    """By side, then as `parts`."""

    def pairs(self, limit: int, groups: Iterable[str] = ()) -> list[tuple[Command, Command]]:
        by: dict[tuple[str, str], dict[str, Command]] = defaultdict(dict)
        for c in self.commands:
            if c.limit == limit and (not groups or c.group in groups):
                by[c.group, c.name][c.side] = c
        return [(x["now"], x["equal"]) for x in by.values()]


def gather(out: Path) -> Runs:
    commands: dict[tuple[str, str, str, int], Command] = {}
    parts: dict[str, Parts] = {}
    fast: dict[str, dict[str, Cost]] = {side: {} for side in ask.SIDES}
    for path in sorted((out / "commands").glob("*.out")):
        for line in path.read_text().splitlines():
            match line.split("\t", 3):
                case ["PARTS", key, text]:
                    parts[key] = json.loads(text)
                case ["FAST", key, side, text]:
                    fast[side][key] = json.loads(text)
                case ["TIME", key, limit, text]:
                    group, side, name = key.split("|", 2)
                    r = json.loads(text)
                    [m] = r["said"]
                    c = commands.setdefault((group, name, side, int(limit)), Command(group, name, side, int(limit)))
                    c.us.append(r["us"])
                    c.beats.append(r["beats"])
                    c.said.append(told(m["text"], m["error"]))
    for c in commands.values():
        if len(set(c.said)) == 1:
            c.said = c.said[:1]
    for path in sorted((out / "memory").glob("*.out")):
        for line in path.read_text().splitlines():
            if line.startswith("TIME"):
                _, key, limit, text = line.split("\t", 3)
                group, side, name = key.split("|", 2)
                commands[group, name, side, int(limit)].kb = json.loads(text)["kb"]
    return Runs(list(commands.values()), parts, fast)


def pack(out: Path) -> None:
    runs = gather(out)
    lines = [asdict(c) for c in runs.commands] + [{"parts": k, **p} for k, p in runs.parts.items()] + [{"fast": runs.fast}]
    (out / "runs.jsonl").write_text("".join(json.dumps(x, ensure_ascii=False, separators=(",", ":")) + "\n" for x in lines))
    (out / "staged.tsv").write_text("".join(f"{name}\t{line}\n" for name in ("old", "fresh") for line in (out / f"{name}.staged").read_text().splitlines()))


def load(out: Path) -> Runs:
    rows = [json.loads(line) for line in (out / "runs.jsonl").read_text().splitlines()]
    parts = {r.pop("parts"): r for r in rows if "parts" in r}
    [fast] = [r["fast"] for r in rows if "fast" in r]
    return Runs([Command(**r) for r in rows if "side" in r], parts, fast)


def spread(xs: list[float]) -> str:
    ys = sorted(xs)
    return f"median {median(ys):.0f}, 95% {ys[int(0.95 * (len(ys) - 1))]:.0f}, most {ys[-1]:.0f}, sum {sum(ys) / 1000:.1f} s"


def staged(out: Path) -> None:
    rows = [line.split("\t", 1) for line in (out / "staged.tsv").read_text().splitlines()]
    for part, title in (("old", "step M135's requests"), ("fresh", "new requests")):
        found = {}
        for name, line in rows:
            if name == part:
                c = line.split("\t")
                found[c[0]] = (ask.side(c[1:9]), ask.side(c[9:17]))
        print(f"\n== the finder alone, {title}: {len(found)}")
        for kind in dict.fromkeys(k.split(":")[0] for k in found):
            some = [x for k, x in found.items() if k.split(":")[0] == kind]
            count: Callable[[Callable[[ask.Staged, ask.Staged], bool]], int] = lambda f, some=some: sum(f(a, b) for a, b in some)  # type: ignore[misc]
            print(f"  {kind:7} {len(some):4}: now {count(lambda a, _: a.reply != '-'):3}, equal {count(lambda _, b: b.reply != '-'):3}, +{count(lambda a, b: a.reply == '-' != b.reply)} -{count(lambda a, b: b.reply == '-' != a.reply)}; "
                  f"answers now that the theorem keeps {count(lambda a, _: a.reply != '-' and a.clear)}; misses of both {count(lambda a, b: a.reply == b.reply == '-')}, "
                  f"of them dearer by 1,000 thousand heartbeats or more {count(lambda a, b: a.reply == b.reply == '-' and b.beats >= a.beats + 1000)}; most heartbeats {max(a.beats for a, _ in some)}, {max(b.beats for _, b in some)}")
        if part == "old":
            recorded = [line.split("\t") for line in (HERE.parent / "m135" / "records.tsv").read_text().splitlines()]
            column = recorded[0].index("sums=1024,final=1024")
            differ = 0
            for r in recorded[1:]:
                a, b = found.pop(r[0])
                reply, steps, divisors, rounds = r[2].split()[:4]
                same = [a.reply if a.reply != "-" else "".join(sorted(a.why)), a.steps, a.divisors, a.rounds, b.reply if b.reply != "-" else "".join(sorted(b.why))]
                differ += same != [reply, int(steps), int(divisors), int(rounds), r[column]]
            print(f"  against scripts/m135/records.tsv, replies, limits, steps, divisors and rounds: {differ} differ, {len(found)} are missing there")


def verdicts(runs: Runs) -> None:
    for limit in (USUAL, *ask.SMALL):
        print(f"\n== the commands at {limit}: outcomes and medians in ms")
        pairs = runs.pairs(limit)
        for group in dict.fromkeys(a.group for a, _ in pairs):
            some = [(a, b) for a, b in pairs if a.group == group]
            kinds: dict[str, list[tuple[Command, Command]]] = {"": some}
            if group in ("sample", "held misses", "held answers"):
                for a, b in some:
                    kinds.setdefault(a.name.split(":")[0], []).append((a, b))
            for kind, xs in kinds.items():
                for i, side in enumerate(("now", "equal")):
                    said = Counter(x[i].outcome for x in xs)
                    print(f"  {f'{group} {kind}':20} {side:5} {len(xs):3}: " + ", ".join(f"{k} {said[k]}" for k in ("direct", "table", "open", "limit", "error") if said[k]) + f"; {spread([x[i].ms for x in xs])}")
        for a, b in pairs:
            key = f"{a.group}, {a.name}"
            if a.verdict in SETTLED and b.verdict in SETTLED and a.verdict != b.verdict:
                print(f"  CONTRADICTION {key}")
            if "error" in (a.verdict, b.verdict) and a.said != b.said:
                print(f"  ERROR {key}: {a.said} {b.said}")
            if a.verdict in SETTLED and b.verdict not in SETTLED:
                print(f"  LOST {key}: {a.outcome} to {b.outcome}")
            if b.verdict in SETTLED and a.verdict not in SETTLED:
                print(f"  gained {key}: {a.outcome} to {b.outcome}, {b.verdict}")
            for c in (a, b):
                if len(c.said) > 1:
                    print(f"  the rounds differ: {key}, {c.side}: {[s.rsplit('|', 1)[0] for s in c.said]}")


def names(runs: Runs) -> None:
    print("\n== the sample by name")
    by: dict[tuple[str, str], list[str]] = defaultdict(list)
    for a, b in runs.pairs(USUAL, ["sample"]):
        by[a.outcome, b.outcome].append(a.name)
    for (x, y), some in sorted(by.items()):
        print(f"  {x} to {y}, {len(some)}: {' '.join(some)}")
    recorded = {r["name"]: r["verdict"] for line in (HERE.parent / "m135b" / "runs.jsonl").read_text().splitlines() for r in [json.loads(line)] if r["kind"] == "time" and r["limit"] == USUAL and r["command"] == "find"}
    print("  against step M135's record of `#logic_neg_find`: " + (", ".join(f"{a.name} was {recorded[a.name]}, is {a.verdict}" for a, _ in runs.pairs(USUAL, ["sample"]) if recorded[a.name] != a.verdict) or "all 77 the same"))


def paired(runs: Runs) -> None:
    print("\n== equal minus now, the median of the paired differences in ms")
    for group in dict.fromkeys(c.group for c in runs.commands):
        xs = [(median(y - x for x, y in zip(a.us, b.us, strict=True)) / 1000, b.ms - a.ms, a, b) for a, b in runs.pairs(USUAL, [group])]
        print(f"  {group:13} {len(xs):3}: {spread([x[0] for x in xs])}; the medians more than 100 ms higher {sum(x[1] > 100 for x in xs)}, lower {sum(x[1] < -100 for x in xs)}")
        for d, _, a, b in sorted((x for x in xs if x[1] > 100), key=lambda x: -x[0]):
            print(f"    slower: {a.name}: {a.ms:.0f} to {b.ms:.0f}, paired {d:.0f}; {a.outcome} to {b.outcome}; thousands of heartbeats {median(a.beats):.0f} to {median(b.beats):.0f}")


def cost(runs: Runs) -> None:
    print("\n== the first way, in thousands of heartbeats")
    for side in ("now", "equal"):
        over = sorted(((c["beats"] - QUARTER, k) for k, c in runs.fast[side].items()), reverse=True)
        print(f"  {side:5} most {over[0][0] + QUARTER} ({over[0][1]}); beyond its quarter of {QUARTER}: {sum(x[0] > 0 for x in over)}")
        whole = sorted(((max(c.beats) - c.limit, c.limit, f"{c.group}|{c.name}") for c in runs.commands if c.side == side), reverse=True)
        for limit in (USUAL, *ask.SMALL):
            here = [x for x in whole if x[1] == limit]
            print(f"        the command beyond {limit}: {sum(x[0] > 0 for x in here)} of {len(here)}, most {here[0][0]} ({here[0][2]})")
    print("\n== the kernel's check, on its own thread")
    for side in ("now", "equal"):
        sides = [(s, k) for k, p in runs.parts.items() for s in p["sides"] if s["side"] == side and s["outcome"] in SETTLED]
        assert all(s["accepted"] for s, _ in sides)
        slow, key = max(sides, key=lambda x: x[0]["kernel"]["micros"])
        dear, dearest = max(sides, key=lambda x: x[0]["kernel"]["beats"])
        print(f"  {side:5} {len(sides)} checks, ms: {spread([s['kernel']['micros'] / 1000 for s, _ in sides])} ({key}, {slow['lines']} lines, {slow['bits']} bits); most heartbeats {dear['kernel']['beats']} ({dearest})")
        for low, high in ((0, 128), (128, 256), (256, 512), (512, 1025)):
            some = [s for s, _ in sides if low < s["bits"] <= high]
            if some:
                print(f"        numbers of {low + 1} to {high} bits: {len(some)} derivations, most {max(s['kernel']['micros'] for s in some) / 1000:.0f} ms, {max(s['lines'] for s in some)} lines")


def work(runs: Runs) -> None:
    """Added after the run: where the clock says slower, is there more work?"""
    print("\n== the search's work on both sides (added after the run)")
    pairs = [(k, p["sides"][0], p["sides"][1]) for k, p in runs.parts.items() if p["sides"]]
    other = [(k, a, b) for k, a, b in pairs if a["outcome"] != b["outcome"] or a["lines"] != b["lines"] or abs(a["search"]["beats"] - b["search"]["beats"]) > 2]
    print(f"  {len(pairs)} requests were searched; no sum of the rounds was refused now for {sum(a['clear'] for _, a, _ in pairs)}; the same outcome and work for {len(pairs) - len(other)}. The others, thousands of heartbeats and ms:")
    for k, a, b in other:
        x, y = (s["outcome"] if s["outcome"] in SETTLED else "miss" for s in (a, b))
        print(f"    {k}: {x} to {y}; {a['search']['beats']} to {b['search']['beats']}; {a['search']['micros'] / 1000:.0f} to {b['search']['micros'] / 1000:.0f}{'' if a['clear'] else '; a sum of the rounds was refused now'}")


def memory(runs: Runs) -> None:
    print("\n== memory that a request needs beyond what its process had, each in a process of its own, in MB")
    xs = [(a, b) for a, b in runs.pairs(USUAL) if a.kb]
    for i, side in enumerate(("now", "equal")):
        top = max((x[i] for x in xs), key=lambda c: c.kb)
        print(f"  {side:5} most {top.kb // 1024} ({top.name}); median {median(x[i].kb for x in xs) // 1024:.0f}")
    a, b = max(xs, key=lambda x: x[1].kb - x[0].kb)
    print(f"  the greatest rise {a.kb // 1024} to {b.kb // 1024} ({a.name}); more than 100 MB higher {sum(x[1].kb > x[0].kb + 102400 for x in xs)}, lower {sum(x[1].kb < x[0].kb - 102400 for x in xs)}")


def main() -> None:
    match sys.argv[1:]:
        case ["pack", d]:
            out = Path(d)
            pack(out)
        case ["read", *d]:
            out = Path(d[0]) if d else HERE
        case _:
            sys.exit(__doc__)
    runs = load(out)
    staged(out)
    for table in (verdicts, names, paired, work, cost, memory):
        table(runs)


if __name__ == "__main__":
    main()
