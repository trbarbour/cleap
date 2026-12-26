#!/usr/bin/env python3
"""Step M56: the requests of the measurement, and the counts (PROTOCOL.md).

    scaling.py write DIR      the requests, as files for `m56`
    scaling.py compare DIR    checks the runs without Lean, and prints the counts

  known    step M30's known requests, as they are
  fresh    its 10,000 fresh systems, with coefficients up to 2
  wide     its 2,000 with coefficients up to 5
  factor   the first 2,000 of `fresh`, each guard times 1, 2, 3, 6 or 10
  large    the same guards times 1, 10, 100 or 1,000; only the divided rows are searched

A guard times f is `f·cs · y + f·k - r ≤ 0` with r from 0 to f - 1. For whole numbers it says what the guard says."""
import ast
import sys
from collections import Counter
from math import gcd
from pathlib import Path
from typing import NamedTuple

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent / "m30"), str(HERE.parent / "m26")]
from cases import Request, files  # noqa: E402
from check import draws  # noqa: E402
from join import derived  # type: ignore[import-not-found,unused-ignore]  # noqa: E402

Row = tuple[list[int], int]
WAYS = {"known": ("plain", "scaled"), "fresh": ("plain", "scaled"), "wide": ("plain", "scaled"), "factor": ("plain", "scaled"), "large": ("scaled",)}


def times(requests: list[Request], tag: str, seed: int, factors: list[int]) -> list[Request]:
    raw = draws(seed)

    def one(row: Row) -> Row:
        f = factors[(next(raw) - 1) % len(factors)]
        return [f * c for c in row[0]], f * row[1] - (next(raw) - 1) % f
    return [r._replace(name=f"{r.name}-{tag}", guards=[one(g) for g in r.guards]) for r in requests]


def sets() -> dict[str, list[Request]]:
    old = files()
    return {name: old[name] for name in ("known", "fresh", "wide")} | {
        "factor": times(old["fresh"][:2000], "f", 56, [1, 2, 3, 6, 10]), "large": times(old["fresh"][:2000], "l", 57, [1, 10, 100, 1000])}


def primitive(row: Row) -> Row:
    g = gcd(*row[0])
    return ([c // g for c in row[0]], -(-row[1] // g)) if g > 1 else row


def bits(rows: list[Row], constant: bool) -> int:
    return max((abs(x).bit_length() for cs, k in rows for x in ([k] if constant else cs)), default=0)


def candidates(rows: list[Row]) -> int:
    """The divisions that the finder tries on these rows in one round: each by 2, 3, … up to its largest coefficient."""
    return sum(max(0, max(map(abs, cs)) - 1) for cs, _ in rows)


class Run(NamedTuple):
    reply: str
    rounds: int
    pivots: int
    facts: int
    evidence: str

    def lines(self) -> list[Row]:
        says = [step.split("=")[1].split(":") for step in self.evidence.split(";")[:-1]]
        return [([int(c) for c in cs.split(",")], int(k)) for cs, k in says]


def read(path: Path, requests: list[Request], ways: tuple[str, ...]) -> list[dict[str, Run]]:
    lines = iter(path.read_text().splitlines())
    out = []
    for r in requests:
        runs = {}
        for way in ways:
            name, value, way_, reply, rounds, pivots, facts, evidence = next(lines).split("\t")
            assert (name, value, way_) == (r.name, "any" if r.value is None else str(r.value), way)
            run = runs[way] = Run(reply, int(rounds), int(pivots), int(facts), evidence)
            if reply == "excluded":
                assert derived((r.unknowns, r.rows()), evidence), f"{name}: the derivation fails"
            elif reply == "point":
                y = ast.literal_eval(evidence)
                assert len(y) == r.unknowns and min(y) >= 0 and all(sum(c * x for c, x in zip(cs, y, strict=True)) + k <= 0 for cs, k in r.rows()), name
            else:
                assert reply == "stopped", (name, reply)
        assert not {"excluded", "point"} <= {x.reply for x in runs.values()}, r.name
        out.append(runs)
    assert next(lines, None) is None
    return out


def spread(xs: list[int]) -> str:
    xs = sorted(xs)
    return f"{xs[len(xs) // 2]} / {xs[len(xs) * 99 // 100]} / {xs[-1]} (sum {sum(xs)})" if xs else "none"


def show(name: str, requests: list[Request], runs: list[dict[str, Run]], ways: tuple[str, ...]) -> None:
    rows = [r.rows() for r in requests]
    divided = [[primitive(x) for x in rs] for rs in rows]
    changed = [sum(a != b for a, b in zip(x, y, strict=True)) for x, y in zip(rows, divided, strict=True)]
    tighter = [sum(gcd(*cs) > 1 and k % gcd(*cs) != 0 for cs, k in rs) for rs in rows]
    print(f"{name}: {len(requests)} requests, {sum(map(len, rows))} rows; divided {sum(changed)} rows in {sum(c > 0 for c in changed)} requests, "
          f"constant rounded in {sum(tighter)} rows of {sum(t > 0 for t in tighter)} requests")
    print("  (median / 99% / most)")
    for title, x in (("before", rows), ("after", divided)):
        print(f"  input {title}: bits of a coefficient {spread([bits(r, False) for r in x])}; of a constant {spread([bits(r, True) for r in x])}; candidates {spread([candidates(r) for r in x])}")
    for way in ways:
        mine = [x[way] for x in runs]
        print(f"  {way}: {dict(sorted(Counter(x.reply for x in mine).items()))} stops {dict(Counter(x.evidence for x in mine if x.reply == 'stopped'))}; rounds {spread([x.rounds for x in mine])}; "
              f"steps {spread([x.pivots for x in mine])}; facts {spread([x.facts for x in mine])}")
    if len(ways) < 2:
        return
    print(f"  replies plain, scaled: {dict(sorted(Counter((x['plain'].reply, x['scaled'].reply) for x in runs).items()))}")
    lost = [r.name for r, x in zip(requests, runs, strict=True) if x["scaled"].reply == "stopped" != x["plain"].reply]
    print(f"  answered plain and not scaled: {len(lost)} {' '.join(lost[:12])}")
    for title, keep in (("divided requests", True), ("other requests", False)):
        both = [x for x, c in zip(runs, changed, strict=True) if (c > 0) == keep]
        same = sum(x["plain"] == x["scaled"] for x in both)
        out = [x for x in both if x["plain"].reply == x["scaled"].reply == "excluded"]
        print(f"  {title}: {len(both)}, of which the same run {same}; excluded both ways {len(out)}")
        for way in ways if keep and out else ():
            ls = [x[way].lines() for x in out]
            print(f"    {way}: lines {spread([len(d) for d in ls])}; bits of a derived coefficient {spread([bits(d, False) for d in ls])}; of a derived constant {spread([bits(d, True) for d in ls])}")


def main() -> None:
    mode, out = sys.argv[1], Path(sys.argv[2])
    all_ = sets()
    if mode == "write":
        for name, rs in all_.items():
            (out / f"{name}.in").write_text("".join(r.line() for r in rs))
        return
    runs = {name: read(out / f"{name}.out", rs, WAYS[name]) for name, rs in all_.items()}
    for name, rs in all_.items():
        show(name, rs, runs[name], WAYS[name])
    # Whatever the factor, the divided rows are those of the first requests, so the finder does the same. Only rows without coefficients keep their larger constants.
    for name in ("factor", "large"):
        for r, base, x, y in zip(all_[name], all_["fresh"], runs[name], runs["fresh"], strict=False):
            if any(not any(cs) for cs, _ in r.guards):
                continue
            assert [primitive(g) for g in r.guards] == [primitive(g) for g in base.guards], r.name
            assert (x["scaled"].reply, x["scaled"].pivots, x["scaled"].facts) == (y["scaled"].reply, y["scaled"].pivots, y["scaled"].facts), r.name
    queries = [line.split("\t") for line in (out / "queries").read_text().splitlines()]
    assert all(a.isdigit() and b.isdigit() for _, a, b in queries)
    mine = [n for n, _, b in queries if int(b)]
    print(f"queries of this tree: {len(queries)}, with rows {sum(int(a) > 0 for _, a, _ in queries)}, rows {sum(int(a) for _, a, _ in queries)}; divided {sum(int(b) for _, _, b in queries)} rows in {len(mine)}: {' '.join(mine)}")


if __name__ == "__main__":
    main()
