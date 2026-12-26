#!/usr/bin/env python3
"""Step M76: checks the runs of `m76` without Lean and compares them.

    summary.py DIR

Each derivation is worked out by `scripts/m26/join.py`, and each point is put into the rows. A limit that reaches every starting table and every bound of a request
must give the old run in every field, as `find_same` and `find_more` say, and a smaller one a halt."""
import sys
from ast import literal_eval
from collections import Counter
from pathlib import Path
from statistics import median
from typing import NamedTuple

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "m26"))
from join import derived  # type: ignore[import-not-found,unused-ignore]  # noqa: E402

SETS = ("m33", "m45", "thousands", "scaled", "constants")
LIMITS = (64, 128)
WAYS = ("old", "m57-64", "m76-64", "m57-128", "m76-128")
Row = tuple[list[int], int]


class Request(NamedTuple):
    name: str
    unknowns: int
    rows: list[Row]


class Run(NamedTuple):
    reply: str
    work: tuple[int, int, int]
    nanos: int
    evidence: str

    @property
    def answered(self) -> bool:
        return self.reply in ("excluded", "point")

    @property
    def same(self) -> tuple[str, tuple[int, int, int], str]:
        return self.reply, self.work, self.evidence


class Sizes(NamedTuple):
    first: int
    later: int
    starts: int
    ops: int
    need: int
    table: int
    made: int
    said: int
    summed: int

    @property
    def threshold(self) -> int:
        """The smallest limit with which nothing halts."""
        return max(self.first, self.later, self.need)


def requests(path: Path) -> list[Request]:
    out = []
    for text in path.open():
        name, value, n, guards = text.rstrip("\n").split("\t")
        rows = [([int(c) for c in cs.split(",")], int(k)) for cs, k in (g.split(":") for g in guards.split(";"))]
        if value != "any":
            one = [int(j == 0) for j in range(int(n))]
            rows += [(one, -int(value)), ([-c for c in one], int(value))]
        out.append(Request(f"{name} {value}", int(n), rows))
    return out


checked: set[tuple[str, str]] = set()


def read(path: Path, asked: list[Request]) -> list[Run]:
    out = []
    for text, r in zip(path.open(), asked, strict=True):
        name, value, reply, rounds, pivots, facts, nanos, evidence = text.rstrip("\n").split("\t")
        assert f"{name} {value}" == r.name
        assert evidence != "zero", f"{name}: a pivot on 0"
        if reply in ("excluded", "point") and (r.name, evidence) not in checked:
            if reply == "excluded":
                assert derived((r.unknowns, r.rows), evidence), f"{name}: the derivation fails"
            else:
                y = literal_eval(evidence)
                assert len(y) == r.unknowns and min(y) >= 0 and all(sum(c * x for c, x in zip(cs, y, strict=True)) + k <= 0 for cs, k in r.rows), name
            checked.add((r.name, evidence))
        out.append(Run(reply, (int(rounds), int(pivots), int(facts)), int(nanos), evidence))
    return out


def middle(where: Path, name: str, way: str, asked: list[Request]) -> list[Run]:
    paths = sorted(where.glob(f"{name}.{way}.[0-9]"))
    assert len(paths) == (1 if name == "thousands" else 5), (name, way)
    out = []
    for xs in zip(*(read(p, asked) for p in paths), strict=True):
        assert len({x.same for x in xs}) == 1, name
        out.append(xs[0]._replace(nanos=int(median(x.nanos for x in xs))))
    return out


def read_sizes(path: Path, asked: list[Request], old: list[Run]) -> list[Sizes]:
    out = []
    for text, r, x in zip(path.open(), asked, old, strict=True):
        name, value, reply, *rest = text.rstrip("\n").split("\t")
        z = Sizes(*map(int, rest))
        assert (f"{name} {value}", reply) == (r.name, x.reply)
        assert z.made <= z.need and z.table <= z.threshold and z.starts >= 1, f"{name}: a number over the bound"
        out.append(z)
    return out


def spread(xs: list[int]) -> str:
    xs = sorted(xs)
    return f"median {xs[len(xs) // 2]}, 99% {xs[len(xs) * 99 // 100]}, most {xs[-1]}"


def finder(where: Path, name: str) -> dict[str, int]:
    asked = requests(where / f"{name}.in")
    runs = {way: middle(where, name, way, asked) for way in WAYS}
    old = runs["old"]
    sizes = read_sizes(where / f"{name}.sizes.1", asked, old)
    print(f"\n== {name}: {len(asked)} requests, {sum(z.starts for z in sizes)} starting tables ({sum(z.starts > 1 for z in sizes)} requests with a restart), "
          f"{sum(z.ops for z in sizes)} operations")
    print("  old:", dict(sorted(Counter(x.reply for x in old).items())))
    print("  first table:", spread([z.first for z in sizes]), "; largest bound:", spread([z.need for z in sizes]), "; longest in a table:", spread([z.table for z in sizes]))
    print("  a later starting table longer than the first:", sum(z.later > z.first for z in sizes), "; longer than every bound:", sum(z.later > z.need for z in sizes),
          "; the first longer than every bound:", sum(z.first > z.need for z in sizes))
    shown = [z for z, x in zip(sizes, old, strict=True) if x.reply == "excluded"]
    if shown:
        print("  evidence of exclusions, longest number in a line:", spread([z.said for z in shown]), "; longest product in a sum:", spread([z.summed for z in shown]),
              "; a product longer than all in the run:", sum(z.summed > z.threshold for z in shown))
    for limit in LIMITS:
        a, b = runs[f"m57-{limit}"], runs[f"m76-{limit}"]
        for x, y, w, z, r in zip(old, a, b, sizes, asked, strict=True):
            assert (y.reply == "halted") == (z.need > limit), f"{r.name}: step M57 on the wrong side of {limit}"
            assert (w.reply == "halted") == (z.threshold > limit), f"{r.name}: on the wrong side of {limit}"
            assert y.reply == "halted" or y.same == x.same, r.name
            assert w.reply == "halted" or w.same == x.same, r.name
            # The first table is looked at before all else.
            assert w.evidence.startswith("start ") == (z.first > limit) or (z.first <= limit < z.later), f"{r.name}: another reason"
        restarts = sum(w.evidence.startswith("start ") and z.first <= limit for w, z in zip(b, sizes, strict=True))
        lost57 = Counter(x.reply for x, y in zip(old, a, strict=True) if x.answered and not y.answered)
        lost76 = Counter(x.reply for x, y in zip(old, b, strict=True) if x.answered and not y.answered)
        only = [(x, r) for x, y, w, r in zip(old, a, b, asked, strict=True) if y.answered and not w.answered]
        print(f"  {limit} digits: step M57 halts {sum(y.reply == 'halted' for y in a)}, lost {dict(sorted(lost57.items()))}; here "
              f"{sum(w.evidence.startswith('start ') for w in b)} at a starting table ({restarts} at a restart) and {sum(w.evidence.startswith('long ') for w in b)} "
              f"at an operation, lost {dict(sorted(lost76.items()))}")
        print(f"    answered by step M57 and not here: {len(only)} {dict(sorted(Counter(x.reply for x, _ in only).items()))}", *[r.name for _, r in only[:3]])
    times = {way: sum(x.nanos for x in xs) for way, xs in runs.items()}
    if name != "thousands":
        print("  time:", ", ".join(f"{way} {t / 1e6:.2f} ms (median {median(x.nanos for x in runs[way]) / 1e3:.1f} µs)" for way, t in times.items()))
    return times


def long(where: Path) -> None:
    print("\n== long: the first phase of one round, 20 systems of each kind")
    lines = {limit: [t.rstrip("\n").split("\t") for t in (where / f"long.{limit}").open()] for limit in LIMITS}
    for limit, rows in lines.items():
        for name, size, before, here in rows:
            assert here == (f"start {size}" if int(size) > limit else before), name
        kinds = sorted({tuple(map(int, name.split(":")[1:3])) for name, *_ in rows})
        for n, digits in kinds:
            part = [t for t in rows if t[0].startswith(f"L:{n}:{digits}:")]
            print(f"  limit {limit}, {n} unknowns, {digits} digits: step M57 {dict(sorted(Counter(t[2].split(' ')[0] for t in part).items()))}, "
                  f"here {dict(sorted(Counter(t[3].split(' ')[0] for t in part).items()))}")


def main() -> None:
    where = Path(sys.argv[1])
    times = {name: finder(where, name) for name in SETS}
    print("\nm33 and m45 together:", ", ".join(f"{way} {sum(times[s][way] for s in ('m33', 'm45')) / 1e6:.2f} ms" for way in WAYS))
    long(where)
    print(f"\n{len(checked)} derivations and points checked without Lean")


if __name__ == "__main__":
    main()
