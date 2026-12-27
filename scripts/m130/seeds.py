#!/usr/bin/env python3
"""Step M130: the output of `m130` against PROTOCOL.md: the replay without Lean, the counts, the causes and the rules.

    seeds.py DIR"""
import sys
from collections import Counter, defaultdict
from functools import cache
from itertools import groupby
from pathlib import Path
from typing import NamedTuple

SETS = ("near", "near2", "coupled", "small", "crowded", "later")
KINDS = ("cut", "sum", "own", "idle")
LIMITS = ("tight", "15", "60")
WAYS = ("both", "dominance")
Row = tuple[tuple[int, ...], int]
Key = tuple[str, str, str, str]
COUNTS: defaultdict[Key, Counter[str]] = defaultdict(Counter)
LONGER: defaultdict[tuple[str, str], Counter[str]] = defaultdict(Counter)
REPLAYED: Counter[str] = Counter()


class Run(NamedTuple):
    verdict: str
    evidence: str
    change: str
    steps: int
    rounds: int
    facts: int
    evicted: int
    seed: str

    @property
    def answered(self) -> bool:
        return self.verdict != "stopped"


def row(text: str) -> Row:
    cs, k = text.split(":")
    return tuple(map(int, cs.split(","))), int(k)


@cache
def system(text: str) -> tuple[Row, ...]:
    return tuple(map(row, text.split(";")))


@cache
def replay(guards: str, n: int, verdict: str, evidence: str) -> None:
    """The evidence of an answer, worked out again."""
    rows = system(guards)
    REPLAYED[verdict] += 1
    if verdict == "point":
        y = tuple(map(int, evidence.split(",")))
        assert len(y) == n and min(y) >= 0
        assert all(sum(c * x for c, x in zip(cs, y, strict=True)) + k <= 0 for cs, k in rows)
        return
    *lines, last = evidence.split("|")
    seen: list[Row] = []

    def look(src: str) -> Row:
        at = int(src[1:])
        return rows[at] if src[0] == "r" else seen[at] if src[0] == "l" else (tuple(-int(i == at) for i in range(n)), 0)

    for text in lines:
        how, says = text.split("=")
        if "/" in how:
            src, d = how.split("/")
            cs, k = look(src)
            assert int(d) > 0 and all(c % int(d) == 0 for c in cs)
            got = (tuple(c // int(d) for c in cs), -(-k // int(d)))
        else:
            parts = [(int(m), look(s)) for m, s in (p.split("*") for p in how.split("+"))]
            assert all(m >= 0 for m, _ in parts)
            got = (tuple(sum(m * cs[i] for m, (cs, _) in parts) for i in range(n)), sum(m * k for m, (_, k) in parts))
        assert got == row(says)
        seen.append(got)
    cs, k = look(last)
    assert min(cs) >= 0 and k > 0


def change(a: Run, b: Run) -> str:
    if a.answered and b.answered:
        assert a.verdict == b.verdict
        return "same" if a.evidence == b.evidence else "evidence"
    return "lost" if a.answered else "gained" if b.answered else "neither"


def cause(fresh: Run, narrower: Run, wider: Run) -> str:
    """What a change of `seeded` against `fresh` is put down to."""
    slot = narrower.answered != fresh.answered
    seed = wider.answered != fresh.answered
    return "either" if slot and seed else "slot" if slot else "seed" if seed else "both together"


def read(where: Path, name: str) -> int:
    given = {f[0]: (int(f[2]), f[3]) for f in (t.rstrip("\n").split("\t") for t in (where / f"{name}.in").open())}
    requests = 0
    with (where / f"{name}.out").open() as out:
        for key, group in groupby((t.rstrip("\n").split("\t") for t in out), key=lambda f: f[0]):
            requests += 1
            n, guards = given[key]
            runs: dict[tuple[str, str, str, str], Run] = {}
            for _, limit, way, kind, arm, seed, verdict, evidence, said, steps, rounds, facts, evicted in group:
                run = Run(verdict, evidence, said, int(steps), int(rounds), int(facts), int(evicted), seed)
                if run.answered:
                    replay(guards, n, verdict, evidence)
                runs[limit, way, kind, arm] = run
            assert len({r.verdict for r in runs.values() if r.answered}) <= 1, key
            for (limit, way, kind, arm), run in runs.items():
                if arm == "fresh":
                    continue
                fresh = runs[limit, way, "", "fresh"]
                assert run.change == change(fresh, run), key
                c = COUNTS[name, limit, way, kind or "narrower"]
                if arm == "longer":
                    LONGER[way, limit][run.change] += 1
                    continue
                if arm == "wider":
                    c[f"wider {run.change}"] += 1
                    continue
                c["requests"] += 1
                c["fresh answers"] += fresh.answered
                c[run.change] += 1
                c["fresh steps"] += fresh.steps
                c["steps"] += run.steps
                if fresh.answered and run.answered:
                    c["fresh steps, both answer"] += fresh.steps
                    c["steps, both answer"] += run.steps
                if run.change in ("lost", "gained"):
                    c[f"{run.change} {fresh.verdict if fresh.answered else run.verdict}"] += 1
                    c[f"{run.change}: {(run if fresh.answered else fresh).evidence}"] += 1
                    if run.change == "gained" and arm == "seeded":
                        c["gained, and by twice the rounds and steps"] += runs[limit, way, "", "longer"].answered
                    if arm == "seeded":
                        c[f"{run.change} by {cause(fresh, runs[limit, way, '', 'narrower'], runs[limit, way, kind, 'wider'])}"] += 1
    return requests


def show(label: str, c: Counter[str]) -> None:
    """A line for a set, and the details for all sets together."""
    def named(*names: str) -> str:
        return ", ".join(f"{x} {c[x]}" for x in names)

    print(f"  {label}: {named('requests', 'fresh answers', 'same', 'evidence', 'lost', 'gained')}")
    if label != "all":
        return
    if c["lost"] or c["gained"]:
        print("     ", ", ".join(f"{k} {v}" for k, v in sorted(c.items()) if k.startswith(("lost ", "gained ", "lost:", "gained:", "gained,"))))
    if c["wider same"] + c["wider evidence"] + c["wider lost"] + c["wider gained"]:
        print(f"      with one slot more: {named('wider same', 'wider evidence', 'wider lost', 'wider gained')}")
    print(f"      steps {c['fresh steps']} to {c['steps']}, where both answer {c['fresh steps, both answer']} to {c['steps, both answer']}")


def main() -> None:
    where = Path(sys.argv[1])
    sizes = {name: read(where, name) for name in SETS}
    print("requests:", ", ".join(f"{k} {v}" for k, v in sizes.items()))
    print("replayed without Lean, each evidence once for a request:", dict(REPLAYED))
    for way in WAYS:
        for limit in LIMITS:
            for kind in ("narrower", *KINDS):
                print(f"\n== {way}, limit {limit}, {kind}")
                for name in SETS:
                    show(name, COUNTS[name, limit, way, kind])
                show("all", sum((COUNTS[name, limit, way, kind] for name in SETS), Counter()))
    print("\nafterwards, not in the protocol: answers of the fresh search with twice the rounds and steps, against", ", ".join(f"{w} {x}: {dict(LONGER[w, x])}" for w in WAYS for x in LIMITS))
    print("\nrules, with both ways to retire:")
    for limit in LIMITS:
        for kind in KINDS:
            cs = {name: COUNTS[name, limit, "both", kind] for name in SETS}
            total: Counter[str] = sum(cs.values(), Counter())
            harmless = all(c["lost"] <= 0.005 * c["fresh answers"] for c in cs.values() if c["fresh answers"] >= 100)
            worth = total["gained"] - total["lost"] >= 0.01 * total["fresh answers"] and all(c["lost"] <= c["gained"] for c in cs.values() if c["requests"] >= 100)
            second = total["lost"] >= 0.01 * total["fresh answers"]
            print(f"  limit {limit}, {kind}: lost {total['lost']}, gained {total['gained']} of {total['fresh answers']}; harmless {harmless}, worth it {worth}, a second try brings 1% back {second}")


if __name__ == "__main__":
    main()
