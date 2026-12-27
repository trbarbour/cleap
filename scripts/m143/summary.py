#!/usr/bin/env python3
"""Step M143: the tables of doc/reports/REPORT-M143.md, from the files that `measure.py` wrote.

    python3 scripts/m143/summary.py typed DIR | judge DIR | time DIR

`DIR` may be `scripts/m143/data`, which has the records of the report. It works out by itself what is right, and stops where Lean says something else. The replay of a derivation is step M138's."""

from __future__ import annotations

import statistics
import sys
from collections import Counter, defaultdict
from collections.abc import Sequence
from fractions import Fraction
from math import ceil
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import measure as m  # noqa: E402

Row = tuple[tuple[int, ...], int]
"""`c · x + k ≤ 0`, with the innermost unknown first."""


def dot(cs: Sequence[int], xs: Sequence[int]) -> int:
    return sum(c * x for c, x in zip(cs, xs, strict=True))


def system(s: dict[str, Any]) -> list[Row]:
    return [(tuple(cs), k) for _, cs, k in s["rows"]]


def contradiction(rows: Sequence[Row], n: int, d: dict[str, Any]) -> bool:
    """Replays a derivation. Its last row must have no negative coefficient and a positive constant."""
    done: list[Row] = []

    def find(src: tuple[str, int]) -> Row | None:
        kind, i = src
        if kind == "unknown":
            return (tuple(-1 if j == i else 0 for j in range(n)), 0) if i < n else None
        among = rows if kind == "row" else done
        return among[i] if i < len(among) and len(among[i][0]) == n else None

    for (kind, a, *rest), cs, k in d["lines"]:
        got: Row | None
        if kind == "sum":
            parts = [(c, find(s)) for c, s in a]
            if any(c < 0 or r is None for c, r in parts):
                return False
            known = [(c, r) for c, r in parts if r is not None]
            got = tuple(sum(c * r[0][j] for c, r in known) for j in range(n)), sum(c * r[1] for c, r in known)
        else:
            of = find(rest[0])
            if a == 0 or of is None or any(c % a for c in of[0]):
                return False
            got = tuple(c // a for c in of[0]), ceil(Fraction(of[1], a))
        if got != (tuple(cs), k):
            return False
        done.append(got)
    last = find(d["last"])
    return last is not None and min(last[0], default=0) >= 0 and last[1] > 0


def valid(s: dict[str, Any], d: dict[str, Any], there: int | None) -> bool:
    """Whether `d` answers the request with the system `s`. `there` is the result of the query's own term at the numbers of `d`, as Lean reads it where it can."""
    rows, n = system(s), s["unknowns"]
    if d["answer"] == "yes":
        xs = d["us"][::-1]
        holds = len(xs) == n and all(dot(c, xs) + k <= 0 for c, k in rows)
        assert there is None or not holds or there == s["value"], "the rows and the term disagree"
        return holds and d["result"] == s["value"]
    return len(d["names"]) == n and system(d) == rows and [r[0] for r in d["rows"]] == [r[0] for r in s["rows"]] and d["value"] == s["value"] and contradiction(rows, n, d["derivation"])


def said(x: dict[str, Any]) -> str:
    return str(x["direct"]["answer"]) if "direct" in x else {"yes": "yes", "no": "no"}.get(x["table"][0], "open")


def typed(out: Path) -> None:
    rs, again = m.load(out / "typed.jsonl"), m.repeated()
    print("set | requests | different | direct: find | direct: sums | answered: show | find | sums | net gain (different)")
    for name in dict.fromkeys(r["set"] for r in rs):
        part = [r for r in rs if r["set"] == name]
        one = [r for r in part if r["key"] not in again]
        net = [r for r in part if said(r["find"]) == "open" != said(r["sums"])]
        direct = [sum("direct" in r[w] for r in part) for w in ("find", "sums")]
        answered = [sum(r["show"][0] in ("yes", "no") for r in part), *(sum(said(r[w]) != "open" for r in part) for w in ("find", "sums"))]
        print(" | ".join(map(str, [name, len(part), len(one), *direct, *answered, f"{len(net)} ({len([r for r in net if r in one])})"])))
    for r in rs:
        got = {w: said(r[w]) for w in ("find", "sums")} | {"show": r["show"][0]}
        answers = {a for a in got.values() if a in ("yes", "no")}
        assert len(answers) <= 1, f"two answers: {r['key']}"
        assert r["truth"] is None or not answers or answers == {"yes" if r["truth"] else "no"}, f"wrong: {r['key']}"
        assert said(r["find"]) == "open" or got["sums"] == got["find"], f"an answer is lost: {r['key']}"
        if d := r["sums"].get("direct"):
            if d["answer"] == "no":
                assert contradiction(system(d), len(d["names"]), d["derivation"]), r["key"]
        if r["set"] == "other" and r["find"] != r["sums"]:
            print(f"another reply: {r['key']}: {said(r['find'])} -> {said(r['sums'])}")
        if r["set"] in ("fallbacks", "later") and said(r["find"]) == "open":
            print(f"new answer: {r['key']}: {said(r['sums'])}" + (" (again)" if r["key"] in again else ""))
    print(f"all {len(rs)}: no wrong answer, none lost; every derivation replayed")


def judge(out: Path) -> None:
    subjects = {(s["key"], s["i"]): s for s in m.load(out / "subjects.jsonl")}
    count: Counter[tuple[str, str]] = Counter()
    for j in m.load(out / "judged.jsonl"):
        right = "accepted" if valid(subjects[j["key"], j["i"]], j["evidence"], j["result there"]) else "refused"
        assert j["verdict"] == right, f"{subjects[j['key'], j['i']]['request']}, {j['what']}: {j['verdict']}, but {right} by the replay"
        count["another request" if j["what"].startswith("from") else j["what"], right] += 1
    print(f"{len(subjects)} requests, {sum(count.values())} verdicts, all as the replay says")
    for what in dict.fromkeys(w for w, _ in count):
        print(f"  {what}: accepted {count[what, 'accepted']}, refused {count[what, 'refused']}")


def timed(out: Path) -> None:
    runs = m.load(out / "time.jsonl") if (out / "time.jsonl.xz").exists() else [r for k in range(3) for r in m.load(out / f"time-{k}.jsonl")]
    by: dict[tuple[str, str], dict[str, list[dict[str, Any]]]] = defaultdict(lambda: defaultdict(list))
    for r in runs:
        by[r["set"], r["request"]][r["way"]].append(r)
    mid = {k: {w: (statistics.median(x["us"] for x in xs) / 1000, statistics.median(x["beats"] for x in xs)) for w, xs in ways.items()} for k, ways in by.items()}
    print("set | requests | way | median ms | 90% | most | sum s | sum of kilo-heartbeats")
    for name in dict.fromkeys(s for s, _ in mid):
        part = [v for (s, _), v in mid.items() if s == name]
        for w in m.WAYS:
            xs = sorted(v[w][0] for v in part)
            print(f"{name} | {len(part)} | {w} | {statistics.median(xs):.0f} | {xs[ceil(0.9 * len(xs)) - 1]:.0f} | {xs[-1]:.0f} | {sum(xs) / 1000:.1f} | {sum(v[w][1] for v in part):.0f}")
    print("\nmore than 100 ms above `find`, median of three (ms: show, find, sums, find again; heartbeats: find, sums)")
    for (s, k), v in mid.items():
        if v["sums"][0] - v["find"][0] > 100:
            print(f"  {s} {k}: {', '.join(f'{v[w][0]:.0f}' for w in m.WAYS)}; {v['find'][1]:.0f}, {v['sums'][1]:.0f}")
    print(f"\nerrors: {Counter((r['way'], r['error']) for r in runs)}")


def main(args: list[str]) -> None:
    match args:
        case [("typed" | "judge" | "time") as what, directory]:
            {"typed": typed, "judge": judge, "time": timed}[what](Path(directory).resolve())
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
