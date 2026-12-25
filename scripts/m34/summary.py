#!/usr/bin/env python3
"""Step M34: checks the runs of `m34` without Lean, and prints the counts.

    summary.py DIR [--z3] [--write]

For each file of requests DIR has the runs `.0`, `.1` and `.20`, with that many splits allowed. Each tree is worked out here: the two rows of a split are
built from its two numbers, and each leaf by `scripts/m26/join.py`. Each point is put into the rows. A reply without a split must be the same in all
three runs, and for the known requests that of step M30. `gained.tsv` beside this file has the trees of the requests that stay open without a split; `--write` writes it. DIR/single.in gets, for
each request that is excluded only with splits or that stays open, the two sides of every single split up to K, and `single.py` reads the answers.
`--z3` (the package z3-solver) asks Z3 about the requests that stay open, and how large a box around each gained request is. That is an
observation from outside: nothing else rests on it."""
import ast
import sys
from collections import Counter
from pathlib import Path
from typing import NamedTuple

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent / "m26")]
from join import derived  # type: ignore[import-not-found,unused-ignore]  # noqa: E402
from manifest import Row  # noqa: E402

FILES = ("known", "permuted", "neighbours", "fresh", "wide", "new", "small", "coupled", "wider")
GAINED = HERE / "gained.tsv"
K = 30


class Request(NamedTuple):
    name: str
    value: str
    unknowns: int
    guards: str

    def rows(self) -> list[Row]:
        guards = [([int(c) for c in cs.split(",")], int(k)) for cs, k in (g.split(":") for g in self.guards.split(";"))]
        if self.value == "any":
            return guards
        one = [int(j == 0) for j in range(self.unknowns)]
        return [*guards, (one, -int(self.value)), ([-c for c in one], int(self.value))]


class Run(NamedTuple):
    name: str
    value: str
    reply: str
    splits: int
    pivots: int
    micros: int
    size: str
    evidence: str


def sides(n: int, j: int, k: int) -> tuple[Row, Row]:
    return ([int(i == j) for i in range(n)], -k), ([-int(i == j) for i in range(n)], k + 1)


def cut(text: str) -> list[str]:
    """At the bars outside inner braces."""
    out, depth = [""], 0
    for c in text:
        depth += (c == "{") - (c == "}")
        if c == "|" and depth == 0:
            out.append("")
        else:
            out[-1] += c
    return out


def refutes(n: int, rows: list[Row], tree: str) -> bool:
    if not tree.startswith("{"):
        return bool(derived((n, rows), tree))
    place, below, above = cut(tree[1:-1])
    j, k = map(int, place.split(":"))
    low, high = sides(n, j, k)
    return 0 <= j < n and k >= 0 and refutes(n, [*rows, low], below) and refutes(n, [*rows, high], above)


def holds(r: Request, y: list[int]) -> bool:
    return len(y) == r.unknowns and min(y) >= 0 and all(sum(c * x for c, x in zip(cs, y, strict=True)) + k <= 0 for cs, k in r.rows())


def requests(path: Path) -> list[Request]:
    return [Request(name, value, int(n), guards) for name, value, n, guards in (t.rstrip("\n").split("\t") for t in path.open())]


def read(path: Path, asked: list[Request]) -> list[Run]:
    runs = []
    for text, r in zip(path.open(), asked, strict=True):
        name, value, reply, splits, pivots, micros, size, evidence = text.rstrip("\n").split("\t")
        assert (name, value) == (r.name, r.value), text
        if reply == "excluded":
            assert refutes(r.unknowns, r.rows(), evidence), f"{name}: the tree fails"
            assert evidence.count("{") == int(size.split(",")[0]), text
        elif reply == "point":
            assert holds(r, ast.literal_eval(evidence)), f"{name}: the point fails"
        else:
            assert reply == "stopped", text
        runs.append(Run(name, value, reply, int(splits), int(pivots), int(micros), size, evidence))
    return runs


def spread(xs: list[int]) -> str:
    xs = sorted(xs)
    return f"median {xs[len(xs) // 2]}, 99% {xs[len(xs) * 99 // 100]}, most {xs[-1]}"


def ask(r: Request) -> str:
    import z3  # type: ignore[import-untyped,import-not-found,unused-ignore]
    xs = [z3.Int(f"x{j}") for j in range(r.unknowns)]
    s = z3.Solver()
    s.set("timeout", 60000)
    s.add(*[x >= 0 for x in xs], *[z3.Sum([c * x for c, x in zip(cs, xs)]) + k <= 0 for cs, k in r.rows()])
    return str(s.check())


def box(r: Request) -> str:
    """The least upper bound of each unknown in fractions, rounded down, and how many points that box has."""
    import z3  # type: ignore[import-untyped,import-not-found,unused-ignore]
    tops: list[int] = []
    for j in range(r.unknowns):
        xs = [z3.Real(f"x{i}") for i in range(r.unknowns)]
        o = z3.Optimize()
        o.add(*[x >= 0 for x in xs], *[z3.Sum([c * x for c, x in zip(cs, xs)]) + k <= 0 for cs, k in r.rows()])
        h = o.maximize(xs[j])
        assert o.check() == z3.sat
        top = o.upper(h)
        if not z3.is_rational_value(top):
            return f"unknown {j} has no bound"
        tops.append(top.numerator_as_long() // top.denominator_as_long())
    points = 1
    for t in tops:
        points *= t + 1
    return f"box {tops}, {points} points"


def main() -> None:
    where = Path(sys.argv[1])
    gained, left = [], []
    for name in FILES:
        asked = requests(where / f"{name}.in")
        none, one, all_ = (read(where / f"{name}.{b}", asked) for b in (0, 1, 20))
        open_ = [i for i, run in enumerate(none) if run.reply == "stopped"]
        for i, run in enumerate(none):
            if run.reply != "stopped":
                assert run.evidence == one[i].evidence == all_[i].evidence, run.name
        if name == "known":
            m30 = [t.rstrip("\n").split("\t") for t in (HERE.parent / "m30" / "found.tsv").open()]
            assert [(f[0], f[1], f[2]) + ((f[-1],) if f[2] != "stopped" else ()) for f in m30] == [
                (run.name, run.value, run.reply) + ((run.evidence,) if run.reply != "stopped" else ()) for run in none], "without a split, not step M30's replies"
        print(f"\n== {name}: {len(asked)} requests, every tree and every point holds")
        for title, runs in (("no split", none), ("one split", one), ("20 splits", all_)):
            print(f"  {title}:", dict(sorted(Counter(run.reply for run in runs).items())), "seconds:", round(sum(run.micros for run in runs) / 1e6, 2))
        print("  open without a split:", len(open_), "then:", dict(sorted(Counter(all_[i].reply for i in open_).items())))
        print("    splits:", spread([all_[i].splits for i in open_]))
        print("    simplex steps:", spread([all_[i].pivots for i in open_]))
        print("    microseconds:", spread([all_[i].micros for i in open_]))
        gained += [(asked[i], all_[i]) for i in open_ if all_[i].reply == "excluded"]
        left += [asked[i] for i in open_ if all_[i].reply == "stopped"]
    text = "".join(f"{r.name}\t{r.unknowns}\t{r.guards}\t{run.evidence}\n" for r, run in gained)
    if "--write" in sys.argv:
        GAINED.write_text(text)
    assert GAINED.read_text() == text, "the runs differ from gained.tsv"
    print("\n== excluded with splits only, the same as gained.tsv (splits, depth, lines, uses)")
    for asked_, run in gained:
        print(f"  {run.name}: {run.size}; tried {run.splits} splits, {run.pivots} steps", box(asked_) if "--z3" in sys.argv else "")
    print("== open:", len(left), " ".join(r.name for r in left))
    unsat = []
    if "--z3" in sys.argv:
        said = [(ask(r), r) for r in left]
        print("  by Z3:", dict(Counter(s for s, _ in said)))
        unsat = [r for s, r in said if s == "unsat"]
        print("  no solution:", " ".join(r.name for r in unsat) or "none")
    with (where / "single.in").open("w") as out:
        for r in [r for r, _ in gained] + unsat:
            for j in range(r.unknowns):
                for k in range(K + 1):
                    for tag, (cs, c) in zip("LR", sides(r.unknowns, j, k), strict=True):
                        out.write(f"{r.name}@{j},{k}{tag}\t{r.value}\t{r.unknowns}\t{r.guards};{','.join(map(str, cs))}:{c}\n")


if __name__ == "__main__":
    main()
