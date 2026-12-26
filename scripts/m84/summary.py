#!/usr/bin/env python3
"""Step M84: checks and counts the runs that `run.sh DIR` wrote.

    summary.py DIR

An assertion fails if the two ways differ in an answer, if a request needs more runs of `solve` than before, or if a count isn't the one that the answer calls for."""
import re
import sys
from pathlib import Path
from statistics import median
from typing import NamedTuple

SETS = ["old", "deep", "held"]
QUESTIONS = ["tree", "verdict", "search", "explain"]
REPEATS = 3
KINDS = ["first point", "numbers later", "leaf later", "tree", "open"]


class Line(NamedTuple):
    name: str
    nanos: int
    runs: str
    answer: str


def read(path: Path) -> list[Line]:
    out: list[Line] = []
    for text in path.open():
        name, nanos, runs, answer = text.rstrip("\n").split("\t")
        out.append(Line(name, int(nanos), runs, answer))
    return out


class Counted(NamedTuple):
    """The runs of `solve` for one request, by question and way, and how the search ends."""
    runs: dict[tuple[str, str], int]
    answers: dict[str, str]

    @property
    def shared(self) -> bool:
        """Whether some guard can be shared out. If not, no tree is looked for."""
        return self.runs["verdict", "once"] > 0

    @property
    def kind(self) -> str:
        answer = self.answers["search"]
        if self.runs["search", "once"] == 1 and "undecided" not in answer:
            return "first point"
        if ".found" in answer:
            return "numbers later"
        if ".refuted" in answer:
            return "tree" if ".split" in answer.split("Step", 2)[1] else "leaf later"
        return "open"

    def check(self) -> None:
        r, answer = self.runs, self.answers["search"]
        for q in QUESTIONS:
            assert r[q, "once"] <= r[q, "library"], (q, self)
        if not self.shared:
            assert all(r[q, w] == 0 for q in ("tree", "verdict", "explain") for w in ("library", "once")), self
            return
        looks = r["tree", "once"]
        assert r["tree", "library"] == r["search", "library"] and r["verdict", "library"] == 2 * r["search", "library"], self
        assert r["verdict", "once"] == r["search", "once"], self
        # The passes that only listen: one for each trial that begins, and one for the last trials.
        passes, left = divmod(r["search", "library"] - r["search", "once"], looks)
        assert left == 0 and passes <= 4, self
        if ".refuted" in answer:
            steps = re.findall(r"Step\.(split|climb|cycle)", answer)
            assert passes == 0 and looks == len(steps) == r["search", "once"], self
            split, climb = steps.count("split"), steps.count("climb")
            if self.kind == "tree":
                assert r["explain", "library"] == looks + 3 * split + 2 * climb and r["explain", "once"] == looks + split + climb, self
        elif ".undecided" in answer:
            assert passes >= 3, self


def ms(nanos: float) -> str:
    return f"{nanos / 1e6:,.0f} ms" if nanos >= 1e7 else f"{nanos / 1e6:.3f} ms"


def quantile(xs: list[float], q: float) -> float:
    return sorted(xs)[min(len(xs) - 1, int(q * len(xs)))]


def main() -> None:
    out = Path(sys.argv[1])
    print((out / "emitted.txt").read_text())
    for s in SETS:
        counts = {(q, w): read(out / f"{s}.{q}.{w}.count") for q in QUESTIONS for w in ("library", "once")}
        requests: list[Counted] = []
        for i in range(len(counts["tree", "once"])):
            lines = {key: rows[i] for key, rows in counts.items()}
            assert len({x.name for x in lines.values()}) == 1, i
            for q in QUESTIONS:
                assert lines[q, "library"].answer == lines[q, "once"].answer, (s, q, lines[q, "once"].name)
            c = Counted({key: int(x.runs) for key, x in lines.items()}, {q: lines[q, "once"].answer for q in QUESTIONS})
            c.check()
            requests.append(c)
        print(f"{s}: {len(requests)} requests, the answers agree; {sum(c.shared for c in requests)} have a guard that can be shared out")
        times: dict[tuple[str, str], list[float]] = {}
        for q in QUESTIONS:
            for w in ("library", "once"):
                runs = [read(out / f"{s}.{q}.{w}.{k}") for k in range(1, REPEATS + 1)]
                for run in runs:
                    assert [(x.name, x.answer) for x in run] == [(x.name, x.answer) for x in counts[q, w]], (s, q, w)
                times[q, w] = [median(x.nanos for x in same) for same in zip(*runs, strict=True)]
                print(f"  {q}, {w}: single runs {', '.join(ms(sum(x.nanos for x in run)) for run in runs)}")
        for q in QUESTIONS:
            for kind in ["all", *KINDS]:
                some = [i for i, c in enumerate(requests) if kind == "all" or c.kind == kind]
                if not some:
                    continue
                a, b = ([times[q, w][i] for i in some] for w in ("library", "once"))
                n, m = (sum(requests[i].runs[q, w] for i in some) for w in ("library", "once"))
                saved = f"{(sum(a) - sum(b)) / sum(a):.0%}" if sum(a) else "-"
                print(f"  {q}, {kind} ({len(some)}): solve {n:,} and {m:,}; time {ms(sum(a))} and {ms(sum(b))}, saved {saved}; slowest {ms(max(a))} and {ms(max(b))};"
                      f" 99% {ms(quantile(a, 0.99))} and {ms(quantile(b, 0.99))}; slower {sum(y > x for x, y in zip(a, b))}, by at most {ms(max(max(y - x for x, y in zip(a, b)), 0))}")


if __name__ == "__main__":
    main()
