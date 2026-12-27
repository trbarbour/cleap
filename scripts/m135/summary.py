#!/usr/bin/env python3
"""Step M135: checks the runs of `m135` without Lean, and counts misses.

    summary.py DIR SETTING...

Each derivation is worked out by `scripts/m26/join.py` from the original rows, and each point is put into them."""
import sys
from ast import literal_eval
from collections import Counter
from collections.abc import Sequence
from pathlib import Path
from typing import NamedTuple

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent / "m26")]
from join import derived  # type: ignore[import-not-found,unused-ignore]  # noqa: E402

FAMILIES = ("twos", "strip")
KINDS = (*FAMILIES, "purse", "crowd", "circle", "thick", "digits")
Row = tuple[list[int], int]
LEAN = 200_000  # thousands of heartbeats, Lean's own limit for a command


class Request(NamedTuple):
    name: str
    unknowns: int
    rows: list[Row]


class Run(NamedTuple):
    name: str
    reply: str
    steps: int
    divisors: int
    rounds: int
    barriers: tuple[str, ...]
    micros: int
    beats: int
    evidence: str

    @property
    def answered(self) -> bool:
        return self.reply in ("yes", "no")


checked: set[tuple[str, str]] = set()


def requests(path: Path) -> list[Request]:
    out = []
    for text in path.read_text().splitlines():
        name, n, guards = text.split("\t")
        out.append(Request(name, int(n), [([int(c) for c in cs.split(",")], int(k)) for cs, k in (g.split(":") for g in guards.split(";"))]))
    return out


def runs(path: Path) -> list[Run]:
    def number(s: str) -> int:
        return 0 if s == "-" else int(s)

    out = []
    for text in path.read_text().splitlines():
        name, reply, steps, divisors, rounds, barriers, micros, beats, evidence = text.split("\t")
        out.append(Run(name, reply, number(steps), number(divisors), number(rounds), () if barriers == "-" else tuple(barriers.split(",")), number(micros), number(beats), evidence))
    return out


def check(r: Request, x: Run) -> None:
    assert r.name == x.name and "ERROR" not in x.barriers, x.name
    if not x.answered or (x.name, x.evidence) in checked:
        return
    if x.reply == "no":
        assert derived((r.unknowns, r.rows), x.evidence), f"{x.name}: the derivation fails"
    else:
        y = literal_eval(x.evidence)
        assert len(y) == r.unknowns and min(y) >= 0 and all(sum(c * v for c, v in zip(cs, y, strict=True)) + k <= 0 for cs, k in r.rows), x.name
    checked.add((x.name, x.evidence))


def tail(xs: Sequence[int]) -> str:
    ys = sorted(xs)
    return "none" if not ys else f"median {ys[len(ys) // 2]}, 95% {ys[min(len(ys) - 1, len(ys) * 95 // 100)]}, most {ys[-1]}"


def replies(xs: Sequence[Run]) -> str:
    c = Counter(x.reply for x in xs)
    return ", ".join(f"{k} {c[k]}" for k in ("yes", "no", "open", "late", "failed") if c[k])


def main() -> None:
    out, settings = Path(sys.argv[1]), sys.argv[2:]
    asked = {k: requests(out / f"{k}.in") for k in KINDS}
    today = {k: runs(out / f"{k}.today") for k in KINDS}
    found = {(k, s): runs(out / f"{k}.{s}") for k in KINDS for s in settings}
    for (k, s), xs in found.items():
        assert len(xs) == len(asked[k]) == len(today[k]), (k, s)
        for r, x, t in zip(asked[k], xs, today[k], strict=True):
            check(r, x)
            assert t.name == r.name and not (x.answered and t.answered and x.reply != t.reply), f"{r.name}: a contradiction"
    print(f"{len(checked)} different answers were checked on the original rows")

    print("\n== the usual limits: the finder, today's search, and both")
    for k in KINDS:
        xs, ts = found[k, "usual"], today[k]
        both = Counter((x.answered, t.answered) for x, t in zip(xs, ts, strict=True))
        print(f"  {k:7} {len(xs):4} finder: {replies(xs)}; today: {replies(ts)}; both {both[True, True]}, finder alone {both[True, False]}, TODAY ALONE {both[False, True]}, neither {both[False, False]}")
        misses = Counter("+".join(sorted(set(x.barriers))) or "closed" for x in xs if not x.answered)
        for name, count in misses.most_common(6):
            print(f"          {count:4} misses: {name}")
    for k in FAMILIES:
        print(f"  {k}: missed at", " ".join(x.name.split(":")[1] for x in found[k, "usual"] if not x.answered) or "none")

    print("\n== the work with the usual limits")
    every = [x for k in KINDS for x in found[k, "usual"]]
    for word, some in (("answers", [x for x in every if x.answered]), ("misses", [x for x in every if not x.answered])):
        print(f"  {len(some)} {word}: steps {tail([x.steps for x in some])}; divisors {tail([x.divisors for x in some])}")
        print(f"    thousands of heartbeats {tail([x.beats for x in some])} of {LEAN}")
    ts = [t for k in KINDS for t in today[k] if t.answered]
    print(f"  today's search, {len(ts)} answers: microseconds {tail([t.micros for t in ts])}; thousands of heartbeats {tail([t.beats for t in ts])}")
    saved = [t for k in KINDS for x, t in zip(found[k, "usual"], today[k], strict=True) if t.answered and not x.answered]
    print(f"    {len(saved)} of them where the finder misses: microseconds {tail([t.micros for t in saved])}; thousands of heartbeats {tail([t.beats for t in saved])}")

    print("\n== time in microseconds, one after another")
    for how in ("compiled", "interpreted"):
        timed = {k: runs(out / f"{k}.{how}") for k in KINDS}
        for k in KINDS:
            assert [x._replace(micros=0, beats=0) for x in timed[k]] == [x._replace(micros=0, beats=0) for x in found[k, "usual"][: len(timed[k])]], (k, how)
            print(f"  {how:11} {k:7} answers {tail([x.micros for x in timed[k] if x.answered])}; misses {tail([x.micros for x in timed[k] if not x.answered])}")
        print(f"  {how:11} all     misses {tail([x.micros for k in KINDS for x in timed[k] if not x.answered])}")
        print(f"  {how:11} all     misses, thousands of heartbeats {tail([x.beats for k in KINDS for x in timed[k] if not x.answered])}")

    print("\n== one limit changed: answers, gained and lost against the usual, today's answers that are missed, the slowest")
    for s in settings:
        gained = lost = missed = 0
        for k in KINDS:
            for x, u, t in zip(found[k, s], found[k, "usual"], today[k], strict=True):
                gained += x.answered and not u.answered
                lost += u.answered and not x.answered
                missed += t.answered and not x.answered
        xs = [x for k in KINDS for x in found[k, s]]
        names = Counter(b for x in xs for b in set(x.barriers))
        print(f"  {s:22} answers {sum(x.answered for x in xs):4} +{gained} -{lost}; today alone {missed}; slowest {max(x.micros for x in xs)} us; " + ", ".join(f"{b} {c}" for b, c in names.most_common()))
        print("    by kind: " + ", ".join(f"{k} {sum(x.answered for x in found[k, s])}" for k in KINDS))


if __name__ == "__main__":
    main()
