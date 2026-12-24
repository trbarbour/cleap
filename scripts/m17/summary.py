#!/usr/bin/env python3
"""Step M17: checks and counts what `run.sh` measured, for doc/reports/REPORT-M17.md.

    summary.py DIR [--write]

Every certificate is checked again here, in whole numbers and on rows built from the text of the system; this shares no code with Lean. The
answers with the table that asks `freeN` last are compared with `outcomes.tsv` beside this file: system, value or `any`, verdict, multipliers,
or for a request that stays open how the last stage ended. `--write` writes that file instead."""
import ast
import statistics
import sys
from collections import Counter, defaultdict
from collections.abc import Iterable
from pathlib import Path
from typing import NamedTuple

HERE = Path(__file__).resolve().parent
Row = tuple[list[int], int]
SUPPLIED = {("A:12374", "0"), ("A:18771", "0"), ("A:18771", "3")}


class Stage(NamedTuple):
    ending: str
    vector: str
    used: str

    @property
    def kind(self) -> str:
        return "stop" if self.ending.startswith("stop") else self.ending


def lines(where: Path, pattern: str) -> Iterable[list[str]]:
    for part in sorted(where.glob(pattern)):
        for line in part.open():
            yield line.rstrip("\n").split("\t")


def refutes(guards: list[Row], ls: list[int], value: str) -> bool:
    """The sum of the rows, the two of the equation included for a value, has no negative coefficient and is positive."""
    n = len(guards[0][0])
    unit = [1] + [0] * (n - 1)
    system = guards if value == "any" else [*guards, (unit, -int(value)), ([-c for c in unit], int(value))]
    if len(ls) != len(system) or min(ls) < 0:
        return False
    total = [sum(m * cs[j] for m, (cs, _) in zip(ls, system)) for j in range(n)]
    return min(total) >= 0 and sum(m * k for m, (_, k) in zip(ls, system)) > 0


def quantiles(xs: list[int]) -> str:
    xs = sorted(xs)
    return f"median {statistics.median(xs):.0f}, 99% {xs[len(xs) * 99 // 100]}, most {xs[-1]}, in all {sum(xs) // 1000} thousand" if xs else "-"


def show(title: str, counts: Counter) -> None:
    print(title)
    for key, k in sorted(counts.items(), key=str):
        print(f"  {k:6}  {key if isinstance(key, str) else ' | '.join(map(str, key))}")


def residual(where: Path) -> None:
    """M17.2: the 900 requests of step M15, with no table."""
    frozen = {(f[0], f[1]): f[2] for f in (line.rstrip("\n").split("\t") for line in (HERE.parent / "m15/residual.tsv").open())}
    tables: dict[int, Counter] = {200: Counter(), 500: Counter()}
    gained = []
    found = list(lines(where, "residual.out"))
    assert [(f[0], f[1]) for f in found] == list(frozen), "the keys differ"
    pairs = 0
    for f in found:
        key = (f[0], f[1])
        assert f[3] == "true" and f[7] == f[12] == "true", f"{key}: the rows or a check differ"
        guards = ast.literal_eval(f[-1])
        a, b = Stage(*f[4:7]), Stage(*f[9:12])
        for limit, s in ((200, a), (500, b)):
            tables[limit][(s.kind, "a supplied vector" if key in SUPPLIED else frozen[key])] += 1
            assert s.vector == "-" or refutes(guards, ast.literal_eval(s.vector), f[1]), f"{key}: the sum refutes nothing"
        assert a.kind != "sum" or a == b, f"{key}: another vector at the larger limit"
        if a.kind != "sum" and b.kind == "sum":
            gained.append(f"{f[0]} at {f[1]}")
        pairs += f[14] != "-" and b.kind != "sum"
    for limit, counts in tables.items():
        show(f"the 900 requests at {limit}: " + str(dict(Counter({k: sum(c for (x, _), c in counts.items() if x == k) for k in ("sum", "miss", "stop")}))) +
             "; by the outcome in step M15", counts)
    print(f"  gained from 200 to 500: {', '.join(gained)}")
    print(f"  a pair with the equation, where the elimination has nothing: {pairs}")
    for limit, at in ((200, 8), (500, 13)):
        print(f"  the elimination at {limit}, microseconds: {quantiles([int(f[at]) for f in found])}")
    print("  the pairs with the equation, microseconds:", quantiles([int(f[15]) for f in found]))


def tables(where: Path, frozen: dict[tuple[str, str], str]) -> None:
    """M17.3 and M17.4: the whole path."""
    replies: Counter = Counter()
    crossed: Counter = Counter()
    agreement: Counter = Counter()
    by_table: dict[tuple[str, str], dict[tuple[str, str], tuple[str, Stage]]] = defaultdict(dict)
    outcome: dict[tuple[str, str], str] = {}
    missed: dict[tuple[str, str], tuple[str, str]] = {}
    times: dict[tuple[str, str, str], list[tuple[int, ...]]] = defaultdict(list)
    worst: list[tuple[int, str]] = []
    pair_only = []
    for f in [*lines(where, "value.*.out"), *lines(where, "any.*.out")]:
        if f[0] == "#":
            replies[("E" if f[1] == "E" else "A-C", f[2], f[3])] += int(f[4])
            continue
        if f[1] == "pair only":
            pair_only.append(f)
            continue
        name, value, table, old, verdict = f[:5]
        family = "E" if name[0] == "E" else "A-C"
        what = "any" if value == "any" else "value"
        guards_stage = Stage(*f[5:8])
        value_stage = Stage(*f[8:11]) if what == "value" else Stage("no such stage", "-", "-")
        guards = ast.literal_eval(f[-1])
        if verdict == "no result":
            assert refutes(guards, ast.literal_eval(guards_stage.vector), "any"), f"{name}: the guards"
            certificate = guards_stage.vector
        elif verdict == "excluded":
            assert refutes(guards, ast.literal_eval(value_stage.vector), value), f"{name} at {value}"
            certificate = value_stage.vector
        else:
            assert "sum" not in (guards_stage.kind, value_stage.kind), f
            certificate = (guards_stage if what == "any" else value_stage).ending
        crossed[(family, what, table, old, guards_stage.kind, value_stage.kind, verdict)] += 1
        agreement[(family, what, table, f[11] if what == "value" else f[8])] += 1
        by_table[(what, table)][(name, value)] = (verdict, value_stage)
        if table == "last":
            outcome[(name, value)] = f"{verdict}\t{certificate}"
        if what == "value" and table == "last" and verdict == "no result":
            missed[(name, value)] = (Stage(*f[12:15]).kind, "sum" if f[15] != "-" else "nothing")
        ts = tuple(int(x) for x in f[-3].split("/"))
        times[(family, what, table)].append(ts)
        if table == "last":
            worst.append((ts[1] - ts[0], f"{name} {value}"))
    show("replies of the command's checker: set | table | reply", replies)
    show("open requests: set | request | table | old reply | guards | equation | verdict", crossed)
    show("stage 2 against the second pass of step M14: set | request | table |", agreement)
    for what in ("value", "any"):
        assert by_table[(what, "last")].keys() == by_table[(what, "first")].keys(), "the order of the table changes which requests are open"
        assert {k: v[0] for k, v in by_table[(what, "last")].items()} == {k: v[0] for k, v in by_table[(what, "first")].items()}
    print("the order of the table changes neither which requests are open nor a verdict")
    assert frozen.keys() == {k for k, v in by_table[("value", "last")].items() if v[0] != "no result"}, "other requests reach the third stage"
    print("the third stage is reached by exactly the 900 requests of step M15")
    alone = {k for k, v in by_table[("value", "noFree")].items() if v[0] == "excluded"}
    both = {k for k, v in by_table[("value", "last")].items() if v[0] != "open"}
    print(f"without freeN {len(by_table[('value', 'noFree')])} are open and the third stage closes {len(alone)}")
    show("requests that guard sums close: with the equation, this elimination | that of step M15", Counter(missed.values()))
    twenty = [k for k, v in missed.items() if v[1] == "nothing"]
    print(f"  the {len(twenty)} that step M15 lost with the equation:", ", ".join(f"{a} at {b} ({missed[a, b][0]})" for a, b in twenty))
    pairs_failed = Counter(v[0] for k, v in by_table[("value", "noFree")].items() if k in both and k not in alone)
    print(f"  closed by the path and not without freeN: {sum(pairs_failed.values())}")
    print(f"systems that a pair refutes and step M13's limited elimination doesn't, by the table with freeN first (the same multipliers) and last: {dict(Counter((f[0][0], f[3], f[5], f[6]) for f in pair_only))}")
    for key, ts in sorted(times.items()):
        print(f"open requests, {' '.join(key)}, microseconds")
        titles = ["the old reply", "the whole path", "stage 2", *(["stage 3"] if key[1] == "value" else ["the finder with pairs", "the second pass of M14"])]
        for i, title in enumerate(titles):
            print(f"  {title}: {quantiles([t[i] for t in ts])}")
    text = "".join(f"{a}\t{b}\t{v}\n" for (a, b), v in sorted(outcome.items(), key=lambda x: (x[0][1] == "any", x[0][0][0], int(x[0][0][2:]), x[0][1])))
    if "--write" in sys.argv:
        (HERE / "outcomes.tsv").write_text(text)
    else:
        assert text == (HERE / "outcomes.tsv").read_text(), "the answers differ from outcomes.tsv"
        print("the same as outcomes.tsv")


def main() -> None:
    where = Path(sys.argv[1])
    residual(where)
    keys = {(f[0], f[1]): f[2] for f in (line.rstrip("\n").split("\t") for line in (HERE.parent / "m15/residual.tsv").open())}
    tables(where, keys)
    print("both eliminations of one system, whatever the pairs say, and the reply of the path")
    for f in lines(where, "stress.out"):
        print("  " + " | ".join(f))


if __name__ == "__main__":
    main()
