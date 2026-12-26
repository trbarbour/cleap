#!/usr/bin/env python3
"""Step M92: checks the runs of `m92` without Lean, compares the limits, and counts the refusals of each stage.

    summary.py DIR

Step M46's `summary.py` reads the runs, works out each derivation and puts each point into the rows."""
import sys
from collections import Counter, defaultdict
from pathlib import Path
from typing import Any, NamedTuple

from cases import load

m46: Any = load("m46", "summary")

ORDINARY = ("plain", "equal")
LONG = ("long3", "longer", "stretched3", "joined3", "joined4", "huge")
FREE, SUMS, PAIR, C128, C256, C64, TIGHT = "any/any+any", "any/128+256", "256/128+256", "128/128+128", "256/256+256", "64/64+64", "128/128+256"
TIMED = (FREE, SUMS, PAIR, C128, C256)
JOINT = (PAIR, C128, C256, C64, TIGHT)
WAYS = (*TIMED, C64, TIGHT)
STAGES = ("table step", "objective", "terms", "sum", "single", "point", "last sum", "replay")
Limits = tuple[int, int, int]


class Half(NamedTuple):
    wide: str
    refused: int
    ending: str
    rounds: int

    @property
    def first(self) -> str | None:
        """The first refusal. A table or the last sum ends the half, so a refused sum of the rounds came before."""
        kind = self.wide.split("/")[0].rstrip("0123456789")
        if self.wide != "-/":
            return kind
        ending = self.ending.split("/")[0]
        return None if "/" not in self.ending else (f"{ending}, round 1" if self.rounds == 0 else f"{ending}, after a restart") if ending == "start" else ending

    @property
    def last(self) -> str:
        """What ended it, if that was a refusal."""
        ending = self.ending.split("/")[0]
        return ending if "/" in self.ending else "search" if self.wide != "-/" else "none"


class Stages(NamedTuple):
    halves: list[Half]
    most: list[int]
    cuts: int
    lent: int
    starts: list[int]


def half(text: str) -> Half:
    wide, refused, ending, rounds = text.split(",")
    return Half(wide, int(refused), ending, int(rounds))


def stages(path: Path, asked: list[Any]) -> list[Stages]:
    out = []
    for text, r in zip(path.open(), asked, strict=True):
        name, value, a, b, nums, starts = text.rstrip("\n").split("\t")
        assert f"{name} {value}" == r.name
        ns = [int(x) for x in nums.split(",")]
        out.append(Stages([half(x) for x in (a, b) if x != "-"], ns[:8], ns[8], ns[9], [int(x) for x in starts.split(",") if x]))
    return out


def limits(way: str) -> Limits:
    table, rest = way.split("/")
    rounds, final = rest.split("+")
    return int(table), int(rounds), int(final)


def bounds(way: str, n: int) -> list[int]:
    """`Inner.at`, the limit of the last sum, and the larger of the two for the replay's sums."""
    table, rounds, final = limits(way)
    return [table, table + 1, table, rounds, max(table, rounds), 2 * table + n.bit_length(), final, max(rounds, final)]


def runs(where: Path, name: str, way: str, asked: list[Any]) -> list[Any]:
    path = f"{name}.{way.replace('/', '_')}"
    many = [m46.read(p, asked) for p in sorted(where.glob(f"{path}.[0-4]"))]
    out = []
    for xs in zip(*many, strict=True):
        assert len({x._replace(micros=0) for x in xs}) == 1, path
        out.append(xs[0]._replace(micros=sorted(x.micros for x in xs)[len(xs) // 2]))
    return out


def main() -> None:
    where = Path(sys.argv[1])
    lost: dict[str, Counter[str]] = {"ordinary": Counter(), "long": Counter()}
    answers: Counter[str] = Counter()
    clock: Counter[str] = Counter()
    # Not in the protocol, added after the run: the time of the requests that both ways answer.
    both: dict[str, Counter[str]] = {way: Counter() for way in (FREE, SUMS, C128, C256)}
    firsts: dict[str, dict[str, Counter[str]]] = {"ordinary": defaultdict(Counter), "long": defaultdict(Counter)}
    for name in (*ORDINARY, *LONG):
        asked = m46.requests(where / f"{name}.in")
        here = {way: runs(where, name, way, asked) for way in WAYS}
        base = here[FREE]
        group = "long" if name in LONG else "ordinary"
        answers[group] += sum(x.answered for x in base)
        print(f"\n== {name}: {len(asked)} requests, {dict(Counter(x.reply for x in base))}")
        noted = {way: stages(where / f"{name}.{way.replace('/', '_')}.stages", asked) for way in JOINT}
        for way in WAYS[1:]:
            for x, y, r in zip(base, here[way], asked, strict=True):
                assert {x.reply, y.reply} != {"excluded", "point"}, f"{r.name}: a contradiction"
                assert y.answered or y.evidence.startswith(("wide", "table")) or x._replace(micros=0) == y._replace(micros=0), f"{r.name}: another stop without a refusal"
        # Proved as `find_sums`: without a refused table it is step M83's finder. Also where only the tables' limit differs.
        for one, other in ((SUMS, PAIR), (SUMS, TIGHT)):
            for x, y, s in zip(here[one], here[other], noted[other], strict=True):
                if not any(h.ending.split("/")[0] in ("start", "objective", "step") for h in s.halves):
                    assert x._replace(micros=0) == y._replace(micros=0), f"{name}, {other}: not step M83's"
        # Proved as `final_more`.
        assert all(y.answered or not x.answered for x, y in zip(here[C128], here[TIGHT], strict=True)), f"{name}: more room for the last sum loses"
        for way in WAYS[1:]:
            gone = [i for i, (x, y) in enumerate(zip(base, here[way], strict=True)) if x.answered and not y.answered]
            lost[group][way] += len(gone)
            gained = sum(y.answered and not x.answered for x, y in zip(base, here[way], strict=True))
            why = "" if way == SUMS else f", ended by {dict(Counter(noted[way][i].halves[-1].last for i in gone))}"
            print(f"  {way}: lost {len(gone)} {dict(Counter(base[i].reply for i in gone))}{why}, gained {gained}")
        only = sum(a.answered and not b.answered for a, b in zip(here[C128], here[PAIR], strict=True)), sum(a.answered and not b.answered for a, b in zip(here[C256], here[PAIR], strict=True))
        print(f"  answered by {C128} and not by {PAIR}: {only[0]}; by {C256} and not by {PAIR}: {only[1]}")
        for way in JOINT:
            for i in (0, 1):
                counted = Counter(s.halves[i].first or "none" for s in noted[way] if len(s.halves) > i)
                firsts[group][f"{way}, half {i + 1}"] += counted
            restarts = [b for s in noted[way] for b in s.starts]
            again = Counter(h.ending.split("/")[0] for s in noted[way] for h in s.halves if h.rounds > 0)
            ends = Counter(h.ending.split("/")[0] for s in noted[way] for h in s.halves)
            assert len(restarts) >= sum(h.rounds > 0 for s in noted[way] for h in s.halves)
            print(f"  {way}: starting tables made {len(restarts)}, refused in the first round {ends['start'] - again['start']}, refused after a restart {again['start']}, most bits {max(restarts, default=0)}; refused sums {sum(h.refused for s in noted[way] for h in s.halves)}")
            peaks = []
            for k, stage in enumerate(STAGES):
                gap = min(bounds(way, r.unknowns)[k] - s.most[k] for s, r in zip(noted[way], asked, strict=True))
                assert gap >= 0, f"{name}, {way}, {stage}"
                peaks.append(f"{stage} {max(s.most[k] for s in noted[way])} (gap {gap})")
            print(f"  {way}: most bits {', '.join(peaks)}; cuts {sum(s.cuts for s in noted[way])}, with the extra bit used {sum(s.lent for s in noted[way])}")
        if group == "long":
            for way, times in both.items():
                common = [(x.micros, y.micros) for x, y in zip(here[way], here[PAIR], strict=True) if x.answered and y.answered]
                times["requests"] += len(common)
                times[way] += sum(a for a, _ in common)
                times[PAIR] += sum(b for _, b in common)
            for way in TIMED:
                micros = [x.micros for x in here[way]]
                clock[way] += sum(micros)
                print(f"  microseconds, {way}: {m46.spread(micros)}")
    for group, table in firsts.items():
        print(f"\nfirst refusals, {group}")
        for way, counted in table.items():
            print(f"  {way}: {dict(counted.most_common())}")
    print()
    for group, gone_by in lost.items():
        print(f"lost, {group}, of {answers[group]} answers: {dict(gone_by)}")
    print("long sets, microseconds:", {way: f"{t} ({100 * t / clock[FREE] - 100:+.1f}%)" for way, t in clock.items()})
    print("long sets, microseconds where both answer:", {way: dict(times) for way, times in both.items()})
    count: Counter[str] = Counter()
    for text in (where / "instructions").open():
        _, way, number = text.split()
        count[way] += int(number)
    print("ordinary sets, instructions:", {way: f"{t} ({100 * t / count[FREE] - 100:+.1f}%)" for way, t in count.items()})


if __name__ == "__main__":
    main()
