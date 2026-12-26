#!/usr/bin/env python3
"""Step M51: checks the runs of `m51` without Lean, and compares the ways of retiring facts.

    summary.py DIR

DIR is what `run.sh` made. Each derivation is worked out by `scripts/m26/join.py`, and each point is put into the rows. Where step M30 answers, every run with
that limit of facts must have its evidence. No two runs may contradict each other, `off-60` must agree with step M41's finder, and three runs of one way may only differ in their time.
The time of a request is the median of its three runs."""
import importlib.util
import sys
from collections import Counter
from collections.abc import Callable
from pathlib import Path
from typing import Any, NamedTuple

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent / "m34"), str(HERE.parent / "m26")]
spec = importlib.util.spec_from_file_location("m34summary", HERE.parent / "m34" / "summary.py")
assert spec and spec.loader
m34: Any = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m34)

GROUPS = {"step M34's sets": ("known", "permuted", "neighbours", "fresh", "wide", "new", "small", "coupled", "wider"), "neighbours": ("near", "near2"),
          "step M41's new draws": ("small2", "coupled2", "wide2", "wider2"), "crowded": ("crowded",)}
WAYS = ("off-30", "both-30", "off-60", "dominance-60", "evict-60", "both-60", "off-100", "dominance-100", "evict-100", "both-100")
ONCE = ("m41-60", "short-60")
TEN = ("G:1596@1-1", "G:1596@3-1", "G:1596@3-3", "J:3658@2-1", "J:4467@3-1", "Q:6443", "Q:23542", "S:4669", "S:5561", "S:9715")


class Run(NamedTuple):
    reply: str
    rounds: int
    steps: int
    micros: int
    active: int
    peak: int
    archive: int
    came: int
    pushed: int
    evicted: int
    lines: int
    uses: int
    evidence: str

    def short(self) -> str:
        return self.reply if self.reply != "stopped" else f"stopped: {self.evidence}"


def read(path: Path, asked: list[Any], limit: int, archive: int) -> list[Run]:
    runs = []
    for text, r in zip(path.open(), asked, strict=True):
        name, value, reply, rounds, steps, micros, state, size, evidence = text.rstrip("\n").split("\t")
        assert (name, value) == (r.name, r.value), text
        if reply == "excluded":
            assert not evidence.startswith("{") and m34.refutes(r.unknowns, r.rows(), evidence), f"{name}: the derivation fails"
        elif reply == "point":
            assert m34.holds(r, m34.ast.literal_eval(evidence)), f"{name}: the point fails"
        lines, uses = map(int, size.split(",")) if size != "-" else (0, 0)
        active, peak, kept, came, pushed, evicted = map(int, state.split(",")) if state != "-" else (0,) * 6
        assert active <= peak <= limit and kept <= archive, f"{name}: a limit is exceeded"
        assert state == "-" or active == len(r.rows()) + came - pushed - evicted, f"{name}: the facts don't add up"
        runs.append(Run(reply, int(rounds), int(steps), int(micros), active, peak, kept, came, pushed, evicted, lines, uses, evidence))
    return runs


def median(where: Path, name: str, way: str, asked: list[Any]) -> list[Run]:
    first, *others = (read(where / f"{name}.{way}.{k}", asked, int(way.split("-")[1]), 1000) for k in (1, 2, 3))
    found = []
    for x, *ys in zip(first, *others, strict=True):
        assert all(y._replace(micros=x.micros) == x for y in ys), f"{name}: the runs differ"
        found.append(x._replace(micros=sorted([x.micros, *(y.micros for y in ys)])[1]))
    return found


def spread(xs: list[int]) -> str:
    xs = sorted(xs)
    return f"median {xs[len(xs) // 2]}, 95% {xs[len(xs) * 95 // 100]}, 99% {xs[len(xs) * 99 // 100]}, most {xs[-1]}, all {sum(xs)}" if xs else "none"


def main() -> None:
    where = Path(sys.argv[1])
    ten: dict[str, dict[str, Run]] = {}
    for title, files in GROUPS.items():
        runs: dict[str, list[Run]] = {way: [] for way in (*WAYS, *ONCE)}
        names: list[str] = []
        total = left = 0
        for file in files:
            asked = m34.requests(where / f"{file}.in")
            total += len(asked)
            here = {way: median(where, file, way, asked) for way in WAYS}
            here["m41-60"] = read(where / f"{file}.m41-60.1", asked, 60, 0)
            here["short-60"] = read(where / f"{file}.short-60.1", asked, 60, 100)
            for i, r in enumerate(asked):
                mine = {way: xs[i] for way, xs in here.items()}
                assert not {"excluded", "point"} <= {x.reply for x in mine.values()}, f"{r.name}: a contradiction"
                old, off = mine["m41-60"], mine["off-60"]
                assert (old.reply, old.rounds, old.steps, old.evidence) == (off.reply, off.rounds, off.steps, off.evidence), f"{r.name}: not step M41's"
                # step M30's part has the same limit of facts, so its answers can differ between limits, and not within one
                answered = set()
                for limit in ("30", "60", "100"):
                    same_limit = [x for way, x in mine.items() if way.endswith(f"-{limit}") and way != "m41-60"]
                    states = {x.peak > 0 for x in same_limit}
                    assert len(states) == 1, f"{r.name}: step M30's part differs"
                    if states == {False}:
                        assert len({x.evidence for x in same_limit}) == 1 and same_limit[0].reply != "stopped", f"{r.name}: step M30's answer changed"
                        answered.add(limit)
                left += "60" not in answered
                if len(answered) == 3:
                    continue
                names.append(r.name)
                if r.name in TEN:
                    ten[r.name] = mine
                for way, x in mine.items():
                    runs[way].append(x)
        print(f"\n== {title}: {total} requests, step M30 leaves {left} open with 60 facts, and {len(names)} with some limit")
        measures: list[tuple[str, Callable[[Run], int]]] = [
            ("steps", lambda x: x.steps), ("microseconds", lambda x: x.micros), ("most active facts", lambda x: x.peak), ("archive", lambda x: x.archive),
            ("came", lambda x: x.came), ("pushed out", lambda x: x.pushed), ("evicted", lambda x: x.evicted)]
        for way, xs in runs.items():
            print(f"  {way}:", dict(sorted(Counter(x.short() for x in xs).items())))
            if way == "m41-60":
                continue
            for word, get in measures:
                print(f"    {word}:", spread([get(x) for x in xs]))
            print("    lines of the derivation:", spread([x.lines for x in xs if x.reply == "excluded"]))
            print("    rows named:", spread([x.uses for x in xs if x.reply == "excluded"]))
            base = runs[f"off-{way.split('-')[1]}"]
            for reply in ("excluded", "point"):
                lost = [n for n, x, b in zip(names, xs, base, strict=True) if b.reply == reply != x.reply]
                won = [n for n, x, b in zip(names, xs, base, strict=True) if x.reply == reply != b.reply]
                if way[:3] != "off":
                    print(f"    {reply}: lost {len(lost)} {lost[:12]}, gained {len(won)} {won[:12]}")
            same = [(x, b) for x, b in zip(xs, base, strict=True) if x.reply == b.reply == "excluded"]
            if way[:3] != "off":
                print("    excluded by both: lines", sum(x.lines for x, _ in same), "against", sum(b.lines for _, b in same), "- rows named",
                      sum(x.uses for x, _ in same), "against", sum(b.uses for _, b in same))
                hit = [(x, b) for x, b in zip(xs, base, strict=True) if x.evicted]
                print("    with an eviction:", len(hit), dict(sorted(Counter((b.short(), x.short()) for x, b in hit).items())))
    print("\n== the ten")
    assert set(ten) == set(TEN)
    for name in TEN:
        print(f"  {name}")
        for way in (*WAYS, "short-60"):
            x = ten[name][way]
            print(f"    {way}: {x.short() if x.reply == 'stopped' else x.reply} lines {x.lines}, rows {x.uses}, rounds {x.rounds}, steps {x.steps}, most active "
                  f"{x.peak}, archive {x.archive}, pushed {x.pushed}, evicted {x.evicted}, {x.micros} us")


if __name__ == "__main__":
    main()
