#!/usr/bin/env python3
"""Step M80: checks the runs of `m80` without Lean, and compares the policies.

    summary.py DIR

DIR is what `run.sh` made. Each derivation is worked out by `scripts/m26/join.py`, each point is put into the rows, and each certificate of a retired fact is added up here. Three runs of one way may
differ only in their time, `m51-60` and `pairs-60` must agree with `dominance-60`, and no two runs may contradict each other. The time of a request is the median of its three runs."""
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

GROUPS = {"step M51's files": ("known", "permuted", "neighbours", "fresh", "wide", "new", "small", "coupled", "wider", "near", "small2", "coupled2", "wide2", "wider2", "near2", "crowded"),
          "held out": ("crowded2",)}
WAYS = [f"{way}-{facts}" for facts in (15, 30, 60) for way in ("dominance", "joint", "later")] + ["m51-60", "pairs-60"]
Row = tuple[tuple[int, ...], int]


class Run(NamedTuple):
    reply: str
    rounds: int
    steps: int
    probes: int
    micros: int
    active: int
    peak: int
    archive: int
    lines: int
    uses: int
    evidence: str

    def short(self) -> str:
        return self.reply if self.reply != "stopped" else f"stopped: {self.evidence}"


class Gone(NamedTuple):
    """A retired fact."""
    written: int
    own: int
    again: int
    parts: int
    digits: int


class Proofs(NamedTuple):
    archive: int
    compacted: int
    replay: tuple[int, int, int] | None
    gone: list[Gone]


def read(path: Path, asked: list[Any], limit: int) -> list[Run]:
    runs = []
    for text, r in zip(path.open(), asked, strict=True):
        name, value, reply, rounds, steps, probes, micros, state, size, evidence = text.rstrip("\n").split("\t")
        assert (name, value) == (r.name, r.value), text
        if reply == "excluded":
            assert m34.refutes(r.unknowns, r.rows(), evidence), f"{name}: the derivation fails"
        elif reply == "point":
            assert m34.holds(r, m34.ast.literal_eval(evidence)), f"{name}: the point fails"
        lines, uses = map(int, size.split(",")) if size != "-" else (0, 0)
        active, peak, archive = map(int, state.split(",")) if state != "-" else (0, 0, 0)
        assert active <= peak <= limit and archive <= 1000 and int(probes) <= 2000 and int(steps) <= 2000, f"{name}: a limit is exceeded"
        runs.append(Run(reply, int(rounds), int(steps), int(probes), int(micros), active, peak, archive, lines, uses, evidence))
    return runs


def median(where: Path, name: str, way: str, asked: list[Any]) -> list[Run]:
    first, *others = (read(where / f"{name}.{way}.{k}", asked, int(way.split("-")[1])) for k in (1, 2, 3))
    found = []
    for x, *ys in zip(first, *others, strict=True):
        assert all(y._replace(micros=x.micros) == x for y in ys), f"{name}: the runs differ"
        found.append(x._replace(micros=sorted([x.micros, *(y.micros for y in ys)])[1]))
    return found


def row(text: str) -> Row:
    cs, k = text.split(":")
    return tuple(map(int, cs.split(","))), int(k)


def certificate(text: str, active: set[Row]) -> Gone:
    """Adds up the certificate of one retired fact."""
    written, own, again, fact, times, parts = text.split("/")
    (cs, k), m = row(fact), int(times)
    named = [(int(a), row(b)) for a, b in (p.split("*") for p in parts.split("+") if p)]
    assert m > 0 and all(a >= 0 and b in active for a, b in named)
    assert all(m * c <= sum(a * b[0][j] for a, b in named) for j, c in enumerate(cs)) and m * k <= sum(a * b[1] for a, b in named), f"{text}: the certificate fails"
    return Gone(int(written), int(own), int(again), len(named), max(len(str(a)) for a in (m, *(a for a, _ in named))))


def proofs(path: Path) -> dict[tuple[str, str], Proofs]:
    found = {}
    for text in path.open():
        name, value, sizes, replay, active, gone = text.rstrip("\n").split("\t")
        archive, compacted = map(int, sizes.split(","))
        rows = {row(a) for a in active.split(";") if a}
        lines = [int(x) for x in replay.split(",")] if replay != "-" else None
        found[name, value] = Proofs(archive, compacted, (lines[0], lines[1], lines[2]) if lines else None, [certificate(g, rows) for g in gone.split(";") if g])
    return found


def spread(xs: list[int]) -> str:
    xs = sorted(xs)
    return f"median {xs[len(xs) // 2]}, 95% {xs[len(xs) * 95 // 100]}, 99% {xs[len(xs) * 99 // 100]}, most {xs[-1]}, all {sum(xs)}" if xs else "none"


MEASURES: list[tuple[str, Callable[[Run], int]]] = [
    ("steps", lambda x: x.steps), ("steps for certificates", lambda x: x.probes), ("microseconds", lambda x: x.micros), ("most active facts", lambda x: x.peak),
    ("active at the end", lambda x: x.active), ("archive", lambda x: x.archive)]


def main() -> None:
    where = Path(sys.argv[1])
    for title, files in GROUPS.items():
        runs: dict[str, list[Run]] = {way: [] for way in WAYS}
        names: list[tuple[str, str]] = []
        kept: dict[str, dict[tuple[str, str], Proofs]] = {way: {} for way in ("pairs", "joint", "later")}
        total = 0
        for file in files:
            asked = m34.requests(where / f"{file}.in")
            total += len(asked)
            here = {way: median(where, file, way, asked) for way in WAYS}
            for way, known in kept.items():
                known |= {(f"{file} {name}", value): p for (name, value), p in proofs(where / f"{file}.{way}.evidence").items()}
            for i, r in enumerate(asked):
                mine = {way: xs[i] for way, xs in here.items()}
                assert not {"excluded", "point"} <= {x.reply for x in mine.values()}, f"{r.name}: a contradiction"
                assert all(mine[way]._replace(micros=0) == mine["dominance-60"]._replace(micros=0) for way in ("m51-60", "pairs-60")), f"{r.name}: not step M51's"
                if any(x.peak for x in mine.values()):
                    names.append((f"{file} {r.name}", r.value))
                    for way, x in mine.items():
                        runs[way].append(x)
        print(f"\n== {title}: {total} requests, {len(names)} reach the rounds with some limit")
        for way, xs in runs.items():
            print(f"  {way}:", dict(sorted(Counter(x.short() for x in xs).items())))
            for word, get in MEASURES:
                print(f"    {word}:", spread([get(x) for x in xs]))
            base = runs[f"dominance-{way.split('-')[1]}"]
            for reply in ("excluded", "point"):
                lost = [n for n, x, b in zip(names, xs, base, strict=True) if b.reply == reply != x.reply]
                won = [n for n, x, b in zip(names, xs, base, strict=True) if x.reply == reply != b.reply]
                print(f"    {reply}: lost {len(lost)} {lost[:12]}, gained {len(won)} {won[:12]}")
            same = [(x, b) for x, b in zip(xs, base, strict=True) if x.reply == b.reply == "excluded"]
            for word, get in (*MEASURES, ("lines", lambda x: x.lines), ("rows named", lambda x: x.uses)):
                print(f"    excluded by both, {word}:", sum(get(x) for x, _ in same), "against", sum(get(b) for _, b in same))
        both = [key for key in kept["pairs"] if all((p := kept[way].get(key)) and p.replay for way in kept)]
        for way, known in kept.items():
            gone = [g for p in known.values() for g in p.gone]
            print(f"  evidence of {way}-60: {len(known)} states, {len(gone)} retired facts, each checked twice")
            print("    archive:", sum(p.archive for p in known.values()), "lines, compacted", sum(p.compacted for p in known.values()))
            print("    excluded by all three:", len(both), "- lines, written out, nanoseconds of the check:", [sum((known[key].replay or (0, 0, 0))[i] for key in both) for i in range(3)])
            print("    most lines if written out:", max((p.replay[1] for p in known.values() if p.replay), default=0))
            for word, count in (("parts", [g.parts for g in gone]), ("parts if written out", [g.written for g in gone]), ("digits", [g.digits for g in gone]),
                                ("lines of the own proof", [g.own for g in gone]), ("lines of the proof by certificate", [g.again for g in gone])):
                print(f"    {word}:", spread(count))
            print("    retired facts with several parts:", sum(g.parts > 1 for g in gone), "- without any:", sum(g.parts == 0 for g in gone))


if __name__ == "__main__":
    main()
