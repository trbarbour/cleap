#!/usr/bin/env python3
"""Step M75: checks and counts the runs that `run.sh DIR` wrote.

    summary.py DIR

An assertion fails if two ways that are one function differ in any field, or if a count isn't the one that the emitted code allows."""
import sys
from collections import Counter
from pathlib import Path
from statistics import median
from typing import NamedTuple

WAYS = ["original", "once", "named", "first", "m41"]
SAME = ["original", "once", "named"]
RUNS = {"original": 2, "once": 1, "named": 1, "first": 1, "m41": 1}
REPEATS = 5


class Line(NamedTuple):
    name: str
    nanos: int
    runs: str
    work: str
    state: str
    reply: str

    @property
    def result(self) -> tuple[str, str, str, str]:
        return self.name, self.work, self.state, self.reply

    @property
    def kind(self) -> str:
        """Which half ended the search, and how."""
        word = self.reply.split(" ")[0]
        return f"{'first' if self.state == '-' else 'second'} half, {word}"


def read(path: Path) -> list[Line]:
    out: list[Line] = []
    for text in path.open():
        name, nanos, runs, work, state, reply = text.rstrip("\n").split("\t")
        out.append(Line(name, int(nanos), runs, work, state, reply))
    return out


def names(path: Path) -> list[str]:
    return [t.split("\t")[0] for t in path.open()]


def agree(runs: dict[str, list[Line]], what: str) -> None:
    for way in SAME[1:]:
        for a, b in zip(runs[SAME[0]], runs[way], strict=True):
            assert a.result == b.result, (what, way, a, b)


def ms(nanos: float) -> str:
    return f"{nanos / 1e6:,.0f} ms" if nanos >= 1e7 else f"{nanos / 1e6:.3f} ms"


def quantile(xs: list[float], q: float) -> float:
    """Of a sorted list."""
    return xs[min(len(xs) - 1, int(q * len(xs)))]


def main() -> None:
    out = Path(sys.argv[1])
    print("Runs of the first half on the paths of the emitted code")
    print((out / "emitted.txt").read_text(), end="")
    for name in ["old", "held", *sorted(p.name.removesuffix(".once.count") for p in out.glob("held-*.once.count"))]:
        ways = WAYS if name in ("old", "held") else SAME
        counted = {way: read(out / f"{name}.{way}.count") for way in ways}
        for way, lines in counted.items():
            assert [t.name for t in lines] == names(out / f"{name.split('-')[0]}.in"), (name, way)
            assert {t.runs for t in lines} == {str(RUNS[way])}, (name, way, Counter(t.runs for t in lines))
        agree(counted, name)
        # The state is "-" exactly if the first half answers, and then the reply is the one of the first half.
        if "first" in counted:
            for a, b in zip(counted["once"], counted["first"], strict=True):
                assert (a.state == "-") == (not b.reply.startswith("stopped")), (a, b)
                assert a.state != "-" or a.result == b.result, (a, b)
        kinds = Counter(t.kind for t in counted["once"])
        reasons = Counter(t.reply for t in counted["once"] if t.reply.startswith("stopped"))
        print(f"\n{name}: {len(counted['once'])} requests; counted runs " + ", ".join(f"{way} {RUNS[way]}" for way in ways) + "; the results agree")
        print("  " + "; ".join(f"{k} {n}" for k, n in sorted(kinds.items())))
        print("  " + "; ".join(f"{k} {n}" for k, n in sorted(reasons.items())))
        if name not in ("old", "held"):
            continue
        times: dict[str, list[float]] = {}
        for way in WAYS:
            runs = [read(out / f"{name}.{way}.{k}") for k in range(1, REPEATS + 1)]
            for run in runs:
                assert [t.result for t in run] == [t.result for t in counted[way]], (name, way)
            times[way] = [median(t.nanos for t in same) for same in zip(*runs, strict=True)]
            totals = sorted(sum(t.nanos for t in run) for run in runs)
            print(f"  {way}: {ms(sum(times[way]))}; single runs {', '.join(ms(t) for t in totals)}")
        for kind in ["all", *sorted(kinds)]:
            at = [i for i, t in enumerate(counted["once"]) if kind in ("all", t.kind)]
            sums = {way: sum(times[way][i] for i in at) for way in WAYS}
            saved = sums["original"] - sums["once"]
            ratios = sorted(times["once"][i] / times["original"][i] for i in at)
            print(f"  {kind} ({len(at)}): " + ", ".join(f"{way} {ms(s)}" for way, s in sums.items()) +
                  f"; saved {ms(saved)}, {100 * saved / sums['original']:.1f}%, against {ms(sums['first'])} of the first half")
            print(f"    once / original for each request: 1% {quantile(ratios, .01):.2f}, median {quantile(ratios, .5):.2f}, 99% {quantile(ratios, .99):.2f}, "
                  f"most {ratios[-1]:.2f}")
            for way in ("original", "once", "m41"):
                xs = sorted(times[way][i] for i in at)
                print(f"    {way}: median {ms(quantile(xs, .5))}, 99% {ms(quantile(xs, .99))}, slowest {ms(xs[-1])}")
        slower = [i for i, (a, b) in enumerate(zip(times["original"], times["once"], strict=True)) if b > a]
        worst = max((times["once"][i] - times["original"][i] for i in slower), default=0)
        print(f"  slower with one run: {len(slower)} requests, by {ms(worst)} at most")


if __name__ == "__main__":
    main()
