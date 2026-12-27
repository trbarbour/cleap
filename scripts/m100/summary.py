#!/usr/bin/env python3
"""Step M100: the tables of doc/reports/REPORT-M100.md, from the raw data.

    summary.py DIR          prints what stands in summary.txt

Heartbeats are in thousands and times in milliseconds. A request's heartbeats and times are the medians of its rounds."""
import sys
from collections import defaultdict
from dataclasses import dataclass
from pathlib import Path
from statistics import median

ARMS = ("whole", "evidence", "run", "skip", "small")
PARTS = ("read", "parity, or the rule", "fractions", "statement", "kernel", "whole again", "message")


@dataclass(frozen=True)
class Cost:
    ms: float
    beats: float

    @staticmethod
    def read(s: str) -> "Cost":
        t, b = s.split(":")
        return Cost(int(t) / 1000, int(b) / 1000)


def middle(cs: list[Cost]) -> Cost:
    return Cost(median(c.ms for c in cs), median(c.beats for c in cs))


@dataclass
class Data:
    all: dict[tuple[str, str], Cost]
    parts: dict[tuple[str, str], list[Cost]]
    how: dict[tuple[str, str], str]
    size: dict[str, str]
    made: dict[str, float]

    @property
    def keys(self) -> list[str]:
        return sorted(self.size)


def load(path: Path) -> Data:
    costs: dict[tuple[str, str], list[Cost]] = defaultdict(list)
    parts: dict[tuple[str, str], list[list[Cost]]] = defaultdict(list)
    d = Data({}, {}, {}, {}, {})
    texts: dict[str, set[str]] = defaultdict(set)
    for x in path.read_text().splitlines():
        r = x.split("\t")
        if r[0] != "PATH":
            continue
        _, _, key, arm, how, total, split, made, size, text = r
        costs[key, arm].append(Cost.read(total))
        parts[key, arm].append([Cost.read(p) for p in split.split()])
        assert d.how.setdefault((key, arm), how) == how
        d.size[key], d.made[key] = size, int(made) / 1000
        texts[key].add(text)
    assert all(len(t) == 1 for t in texts.values()), "a message differs"
    d.all = {k: middle(v) for k, v in costs.items()}
    d.parts = {k: [middle(list(c)) for c in zip(*v)] for k, v in parts.items()}
    return d


def spread(xs: list[float]) -> str:
    ys = sorted(xs)
    return f"{median(ys):10,.0f} {ys[max(0, -(-95 * len(ys) // 100) - 1)]:10,.0f} {ys[-1]:10,.0f}   total {sum(ys):11,.0f}"


def table(name: str, d: Data, times: bool = True) -> None:
    print(f"\n{name}: {len(d.keys)} requests, one message each; median, 95th percentile, most")
    for a in ARMS:
        print(f"  {a:9} heartbeats {spread([d.all[k, a].beats for k in d.keys])}" + (f"   ms {spread([d.all[k, a].ms for k in d.keys])}" if times else ""))
    best = {k: min(d.all[k, a].beats for a in ("whole", "evidence", "run")) for k in d.keys}
    print(f"  best      heartbeats {spread(list(best.values()))}")
    base = sum(d.all[k, "evidence"].beats for k in d.keys)
    print(f"  the best choice saves {100 * (1 - sum(best.values()) / base):.2f}% of `evidence` in all, and at one request at most {max(100 * (1 - best[k] / d.all[k, 'evidence'].beats) for k in d.keys):.1f}%")
    for a in ARMS:
        if a != "evidence":
            rel = sorted((100 * (d.all[k, a].beats / d.all[k, "evidence"].beats - 1), k) for k in d.keys)
            print(f"  {a:9} against evidence: {100 * (sum(d.all[k, a].beats for k in d.keys) / base - 1):+.2f}% in all; cheaper on {sum(r < 0 for r, _ in rel)}, over 3% dearer on {sum(r > 3 for r, _ in rel)}; from {rel[0][0]:+.1f}% ({rel[0][1]}) to {rel[-1][0]:+.1f}% ({rel[-1][1]})")
    for a in ("whole", "evidence", "run"):
        tot = sum(d.all[k, a].beats for k in d.keys)
        print(f"  parts of {a}: " + ", ".join(f"{p} {sum(d.parts[k, a][i].beats for k in d.keys):,.0f} ({100 * sum(d.parts[k, a][i].beats for k in d.keys) / tot:.1f}%" + (f"; {sum(d.parts[k, a][i].ms for k in d.keys):,.0f} ms)" if times else ")") for i, p in enumerate(PARTS)))
    if times:
        print(f"  elaborating the answer: {sum(d.made.values()):,.0f} ms in all, {max(d.made.values()):.1f} at most")


def each(d: Data) -> None:
    print(f"    {'':34} {'size':17} {'how':20}" + "".join(f"{a:>10}" for a in ARMS) + "    search   (heartbeats)")
    for k in d.keys:
        search = d.parts[k, "evidence"][1].beats + d.parts[k, "evidence"][2].beats
        print(f"    {k.removeprefix('Bridge.'):34} {d.size[k]:17} {d.how[k, 'evidence']:20}" + "".join(f"{d.all[k, a].beats:10,.0f}" for a in ARMS) + f"{search:10,.0f}")


def kernel(*paths: Path) -> None:
    print("\nThe kernel alone, heartbeats (ms); one record and one evidence for each request")
    got: dict[str, dict[str, list[Cost]]] = defaultdict(lambda: defaultdict(list))
    for path in paths:
        for x in path.read_text().splitlines():
            r = x.split("\t")
            if r[0] == "KERNEL":
                got[r[2]][r[3]].append(Cost.read(r[5]))
    names = ("core", "rest, evidence", "rest, run", "both, evidence", "both, run", "whole")
    print(f"    {'':34}" + "".join(f"{n:>16}" for n in names))
    for k in sorted(got):
        print(f"    {k.removeprefix('Bridge.'):34}" + "".join(f"{f'{c.beats:,.0f} ({c.ms:,.0f})':>16}" for c in (middle(got[k][n]) for n in names)))


if __name__ == "__main__":
    here = Path(sys.argv[1])
    for name, file, times in (("Client, open", "open.tsv", True), ("Client, answers", "answers.tsv", True), ("Held out", "generated.tsv", False), ("Against the rules", "against.tsv", True)):
        d = load(here / file)
        table(name, d, times)
        if file != "answers.tsv":
            each(d)
    kernel(here / "kernel.tsv", here / "against.tsv")
