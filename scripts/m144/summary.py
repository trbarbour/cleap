#!/usr/bin/env python3
"""Step M144: the rules of PROTOCOL.md on the runs.

    summary.py DIR     packs DIR/*.out into runs.tsv and texts.json, and prints the summary
    summary.py         prints it from the packed runs

runs.tsv has a line for each command: request, command, limit, microseconds, and the numbers of its messages in texts.json, where each message is there once, in full."""
import json
import re
import sys
from collections import Counter, defaultdict
from pathlib import Path
from statistics import median
from typing import NamedTuple

HERE = Path(__file__).resolve().parent
BARE = re.compile(r"\(deterministic\) timeout|maximum recursion depth")
STAGE = re.compile(r"and it stopped at (.*?), while (.*)\.\n(cuts of the round[^:]*)")
KINDS = ("twos", "strip", "purse", "thick", "digits", "crowd", "circle", "held-thick", "held-digits", "week")


class Run(NamedTuple):
    name: str
    command: str
    limit: int
    us: int
    said: tuple[int, ...]


class Message(NamedTuple):
    error: bool
    text: str


def pack(out: Path) -> None:
    texts: dict[Message, int] = {}
    lines = []
    for file in sorted(out.glob("*.out")):
        for line in file.read_text().splitlines():
            if not line.startswith("TIME\t"):
                continue
            _, key, limit, data = line.split("\t")
            name, command = key.split("|")
            run = json.loads(data)
            said = [texts.setdefault(Message(m["error"], m["text"]), len(texts)) for m in run["said"]]
            lines.append("\t".join([name, command, limit, str(run["us"]), ",".join(map(str, said))]))
    (HERE / "runs.tsv").write_text("\n".join(lines) + "\n")
    (HERE / "texts.json").write_text(json.dumps([m._asdict() for m in texts], ensure_ascii=False, indent=0) + "\n")


def main() -> None:
    if len(sys.argv) > 1:
        pack(Path(sys.argv[1]))
    texts = [Message(m["error"], m["text"]) for m in json.loads((HERE / "texts.json").read_text())]
    groups: dict[tuple[int, str], dict[str, list[Run]]] = defaultdict(lambda: defaultdict(list))
    for line in (HERE / "runs.tsv").read_text().splitlines():
        name, command, at, us, said = line.split("\t")
        run = Run(name, command, int(at), int(us), tuple(int(x) for x in said.split(",") if x))
        groups[run.limit, name][command].append(run)

    def of(run: Run) -> list[Message]:
        return [texts[i] for i in run.said]

    def state(run: Run) -> str:
        ms = of(run)
        if len(ms) != 1:
            return f"{len(ms)} messages"
        if not ms[0].error:
            return "complete"
        if ms[0].text.startswith("#m144_find: undecided"):
            return "both"
        return "bare" if BARE.search(ms[0].text) else "other error"

    print(f"{sum(len(r) for g in groups.values() for r in g.values())} commands, {len({n for _, n in groups})} requests")
    for limit in sorted({limit for limit, _ in groups}, reverse=True):
        here = {n: g for (at, n), g in groups.items() if at == limit}
        print(f"\n== heartbeat limit {limit}: {len(here)} requests")
        states: Counter[tuple[str, str]] = Counter()
        other, unsteady = [], []
        double: dict[str, str] = {}
        for name, g in here.items():
            before, after = g["find"], g["m144"]
            pair = (state(before[0]), state(after[0]))
            states[pair] += 1
            if len({(r.said) for r in before}) > 1 or len({(r.said) for r in after}) > 1:
                unsteady.append(name)
            if pair[0] == "complete" and {r.said for r in before} != {r.said for r in after}:
                other.append(name)
            if pair[1] == "both":
                double[name] = of(after[0])[0].text
        for (a, b), k in sorted(states.items(), key=lambda x: -x[1]):
            print(f"  #logic_neg_find {a}, #m144_find {b}: {k}")
        print(f"  rule A, complete replies with other words: {', '.join(other) or 'none'}")
        print(f"  the same command said two things: {', '.join(unsteady) or 'none'}")
        print("  where the table stopped:")
        places = Counter(m.groups() for t in double.values() if (m := STAGE.search(t)))
        for (what, where, cuts), k in places.most_common():
            print(f"    {k:3} {what}, while {where}; {cuts}")
        reasons = Counter(re.split(r"since |,\nand it", t)[1] for t in double.values())
        print("  the first reason:")
        for why, k in reasons.most_common():
            print(f"    {k:3} {why}")
        if limit != 200_000:
            continue
        print("  ms, median of each command, and of the paired differences (new - old):")
        for kind in KINDS:
            some = {n: g for n, g in here.items() if n.split(":")[0] == kind}
            if not some:
                continue
            old = {n: median(r.us for r in g["find"]) / 1000 for n, g in some.items()}
            new = {n: median(r.us for r in g["m144"]) / 1000 for n, g in some.items()}
            d = {n: median(b.us - a.us for a, b in zip(g["find"], g["m144"], strict=True)) / 1000 for n, g in some.items()}
            print(f"    {kind:12} {len(some):3}: {median(old.values()):8.0f} {median(new.values()):8.0f}   {median(d.values()):+7.1f}   ({min(d.values()):+.0f} to {max(d.values()):+.0f})")
            for n, x in d.items():
                if abs(x) > 100:
                    print(f"      over 100 ms: {n} {x:+.0f} of {old[n]:.0f}, runs {[round(r.us / 1000) for r in some[n]["find"]]} and {[round(r.us / 1000) for r in some[n]["m144"]]}")


if __name__ == "__main__":
    main()
