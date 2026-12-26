#!/usr/bin/env python3
"""Step M58: checks the runs of `m58` without Lean, and compares the sums that are asked for.

    summary.py DIR training|unseen

DIR is what `run.sh` made. Each derivation is worked out by `scripts/m26/join.py`, and each point is put into the rows. No two ways may contradict each other, all
ways must have step M30's evidence where that answers, and three runs of one way may only differ in their time. The time of a request is the median of its three runs."""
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

SETS = ("coupled", "coupled5", "wider", "crowded", "threeway")
KINDS = ("pairs", "all-4", "all-9", "picked-8", "picked-16")
WAYS = ("m51.0", *(f"{k}.{b}" for b in (300, 100) for k in KINDS))


class Run(NamedTuple):
    reply: str
    rounds: int
    steps: int
    micros: int
    ran: bool
    peak: int
    archive: int
    sums: int
    lines: int
    evidence: str

    def short(self) -> str:
        return self.reply if self.reply != "stopped" else f"stopped: {self.evidence}"


def read(path: Path, asked: list[Any], budget: int) -> list[Run]:
    runs = []
    for text, r in zip(path.open(), asked, strict=True):
        name, value, reply, rounds, steps, micros, state, size, evidence = text.rstrip("\n").split("\t")
        assert (name, value) == (r.name, r.value), text
        if reply == "excluded":
            assert not evidence.startswith("{") and m34.refutes(r.unknowns, r.rows(), evidence), f"{name}: the derivation fails"
        elif reply == "point":
            assert m34.holds(r, m34.ast.literal_eval(evidence)), f"{name}: the point fails"
        active, peak, kept, sums = map(int, state.split(",")) if state != "-" else (0,) * 4
        assert active <= peak <= 60 and kept <= 1000 and sums <= budget and int(steps) <= 2000, f"{name}: a limit is exceeded"
        runs.append(Run(reply, int(rounds), int(steps), int(micros), state != "-", peak, kept, sums, int(size.split(",")[0]) if size != "-" else 0, evidence))
    return runs


def median(where: Path, name: str, way: str, asked: list[Any]) -> list[Run]:
    first, *others = (read(where / f"{name}.{way}.{k}", asked, int(way.split(".")[1])) for k in (1, 2, 3))
    found = []
    for x, *ys in zip(first, *others, strict=True):
        assert all(y._replace(micros=x.micros) == x for y in ys), f"{name}: the runs differ"
        found.append(x._replace(micros=sorted([x.micros, *(y.micros for y in ys)])[1]))
    return found


def spread(xs: list[int]) -> str:
    xs = sorted(xs)
    return f"median {xs[len(xs) // 2]}, 95% {xs[len(xs) * 95 // 100]}, 99% {xs[len(xs) * 99 // 100]}, most {xs[-1]}, all {sum(xs)}" if xs else "none"


def show(title: str, names: list[str], runs: dict[str, list[Run]]) -> None:
    print(f"\n== {title}: {len(names)} requests that step M30 leaves open")
    measures: list[tuple[str, Callable[[Run], int]]] = [
        ("microseconds", lambda x: x.micros), ("steps", lambda x: x.steps), ("sums paid for", lambda x: x.sums), ("most active facts", lambda x: x.peak), ("archive", lambda x: x.archive)]
    for way, xs in runs.items():
        print(f"  {way}:", dict(sorted(Counter(x.short() for x in xs).items())))
        for word, get in measures:
            print(f"    {word}:", spread([get(x) for x in xs]))
        print("    lines of the derivation:", spread([x.lines for x in xs if x.reply == "excluded"]))
        base = runs["pairs.300" if way == "m51.0" else f"pairs.{way.split('.')[1]}"]
        for reply in ("excluded", "point"):
            lost = [n for n, x, b in zip(names, xs, base, strict=True) if b.reply == reply != x.reply]
            won = [n for n, x, b in zip(names, xs, base, strict=True) if x.reply == reply != b.reply]
            print(f"    {reply}: lost {len(lost)} {lost[:12]}, gained {len(won)} {won[:12]}")
        same = [(x, b) for x, b in zip(xs, base, strict=True) if x.reply == b.reply == "excluded"]
        print("    excluded by both: lines", sum(x.lines for x, _ in same), "against", sum(b.lines for _, b in same))
    never = [n for i, n in enumerate(names) if all(xs[i].reply == "stopped" for xs in runs.values())]
    print(f"  no way answers {len(never)} {never[:12]}")


def main() -> None:
    where, kind = Path(sys.argv[1]), sys.argv[2]
    every: tuple[list[str], dict[str, list[Run]]] = ([], {way: [] for way in WAYS})
    for name in SETS:
        asked = m34.requests(where / f"{kind}-{name}.in")
        here = {way: median(where, f"{kind}-{name}", way, asked) for way in WAYS}
        names: list[str] = []
        runs: dict[str, list[Run]] = {way: [] for way in WAYS}
        for i, r in enumerate(asked):
            mine = {way: xs[i] for way, xs in here.items()}
            assert not {"excluded", "point"} <= {x.reply for x in mine.values()}, f"{r.name}: a contradiction"
            assert len({x.ran for x in mine.values()}) == 1, f"{r.name}: step M30's part differs"
            if not mine["m51.0"].ran:
                assert len({x.evidence for x in mine.values()}) == 1 and mine["m51.0"].reply != "stopped", f"{r.name}: step M30's answer changed"
                continue
            old, pairs = mine["m51.0"], mine["pairs.300"]
            if pairs.evidence != "sums" and pairs.sums < 300:
                assert old._replace(micros=0, sums=0) == pairs._replace(micros=0, sums=0), f"{r.name}: not step M51's"
            names.append(r.name)
            for way, x in mine.items():
                runs[way].append(x)
        print(f"{name}: {len(asked)} requests")
        show(name, names, runs)
        if name != "threeway":
            every[0].extend(names)
            for way in WAYS:
                every[1][way].extend(runs[way])
    show("all but threeway", *every)


if __name__ == "__main__":
    main()
