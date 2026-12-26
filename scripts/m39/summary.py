#!/usr/bin/env python3
"""Step M39: the numbers of the report, from the files that `run.sh` writes in DIR. PROTOCOL.md says what is measured and what is simulated.

    summary.py DIR"""
import sys
from collections import Counter, defaultdict
from collections.abc import Iterable
from pathlib import Path
from statistics import median
from typing import NamedTuple

SETS = ("client", "narrow", "wide", "equalities", "neighbours", "permuted")
FAMILIES = ("many", "loop", "planted", "large")
PLANS = ("today", "first")
CLASSES = ("both answer", "only M30", "only today, eligible", "only today, not eligible", "neither, eligible", "neither, not eligible")


class Answer(NamedTuple):
    """A line of `m39 answers`."""
    key: str
    eligible: str
    checker: str
    alternatives: str
    today: str
    kind: str
    value: str
    how: str
    finder: str
    finder_kind: str
    finder_value: str
    finder_how: str
    unasked: str

    def group(self) -> str:
        today, finder, asked = self.today != "open", self.finder != "open", self.eligible == "eligible"
        if today and finder:
            return "both answer"
        if finder:
            return "only M30"
        return f"{'only today' if today else 'neither'}, {'eligible' if asked else 'not eligible'}"

    def numbers(self) -> str:
        return self.how[self.how.index("["):] if "[" in self.how else ""


class Stages(NamedTuple):
    """Milliseconds. `whole` is the process beyond one that only reads the request."""
    eligible: float
    rows: float
    search: float
    table: float
    read: float
    convert: float
    kernel: float

    def finding(self) -> float:
        return self.eligible + self.rows + self.search

    def total(self) -> float:
        return self.finding() + self.read + self.convert + self.kernel


def stages(fields: list[str]) -> Stages:
    return Stages(*(int(x) / 1000 for x in fields))


def middle(xs: list[Stages]) -> Stages:
    return Stages(*(median(x[i] for x in xs) for i in range(len(Stages._fields))))


def spread(xs: Iterable[float]) -> str:
    """Median, 95th percentile (the smallest value that 95% don't exceed) and the most."""
    s = sorted(xs)
    return " / ".join(f"{x:.3g}" for x in (median(s), s[-(-95 * len(s) // 100) - 1], s[-1])) if s else "-"


def least(xs: Iterable[float]) -> str:
    """For differences: median, the 5th percentile and the least, which is the worst loss."""
    s = sorted(xs)
    return " / ".join(f"{x:.3g}" for x in (median(s), s[len(s) - -(-95 * len(s) // 100)], s[0])) if s else "-"


class Plans(NamedTuple):
    """The time of each plan for one request, in milliseconds."""
    today: float
    first: float
    after: float
    late: float
    today_fast: float
    after_fast: float


def plans(a: Answer, today: Stages, first: Stages) -> Plans:
    """`today` and `first` as measured. `after` and `late` are sums; `_fast` decides by the search in the interpreter and not by `Meta`."""
    replay = today.convert + today.kernel
    miss = a.today == "open"
    # what M30 costs on this request, with the kernel's check of what it found
    asked = first.finding() + (first.convert + first.kernel if a.finder != "open" else 0)
    second = 0.0 if not miss else asked - (replay if a.finder != "open" else 0)
    return Plans(today.total(), first.total(), today.total() + second, today.total() + (asked if miss else 0), today.table + replay, today.table + replay + second)


def answers(out: Path, name: str) -> dict[str, Answer]:
    rows = [Answer(*line.rstrip("\n").split("\t")) for line in (out / f"{name}.answers").open()]
    return {a.key: a for a in rows}


def report_answers(name: str, rows: dict[str, Answer]) -> None:
    counts = Counter(a.group() for a in rows.values())
    print(f"\n== {name}, answers: " + "; ".join(f"{c}: {counts[c]}" for c in CLASSES if counts[c]))
    both = [a for a in rows.values() if a.today == a.finder == "yes"]
    for what, some in (("any result", [a for a in both if a.key.endswith(" any")]), ("a value", [a for a in both if not a.key.endswith(" any")])):
        other = [a for a in some if a.value != a.finder_value]
        same = [a for a in some if a.value == a.finder_value]
        print(f"  both say yes to {what}: {len(some)}; another result: {len(other)}; the same with other numbers: {sum(bool(a.numbers()) and a.numbers() != a.finder_how for a in same)}"
              f"; today's shows no numbers: {sum(not a.numbers() for a in same)}")
        if name == "client":
            for a in other:
                print(f"    {a.key}: today {a.value}, {a.how}; M30 {a.finder_value}, numbers {a.finder_how}")
    print("  both say no, today by: " + ", ".join(f"{k}: {n}" for k, n in Counter(a.kind for a in rows.values() if a.today == a.finder == "no").most_common()))
    if name == "client":
        print("  with choices: " + str(dict(Counter((a.eligible, a.today) for a in rows.values() if int(a.alternatives) > 1))))
        print("  own checker or hints: " + str([(a.key, a.eligible, a.today, a.finder) for a in rows.values() if a.checker != "library"]))
        print("  not eligible, and M30 would answer: " + str([(a.key, a.today, a.unasked) for a in rows.values() if a.eligible != "eligible" and a.unasked != "open"]))


def table(title: str, some: list[tuple[Answer, Stages, Stages]], over: int = 0) -> None:
    if not some:
        return
    ps = [plans(*x) for x in some]
    print(f"  {title} ({len(some)}{f', and {over} without an end' if over else ''}), milliseconds: median / 95% / most")
    for plan in Plans._fields:
        print(f"    {plan:11} {spread(getattr(p, plan) for p in ps):24} saved against today: median / 5% / least: "
              f"{least((p.today_fast if plan == 'after_fast' else p.today) - getattr(p, plan) for p in ps)}")
    print(f"    today: read {spread(t.read for _, t, _ in some)}; kernel {spread(t.kernel for _, t, _ in some)}; search in the interpreter {spread(t.table for _, t, _ in some)}")
    asked = [(a, t, f) for a, t, f in some if a.eligible == "eligible"]
    print(f"    M30: eligible {spread(f.eligible for _, _, f in some)}; rows {spread(f.rows for _, _, f in asked)}; search {spread(f.search for _, _, f in asked)}; "
          f"convert {spread(f.convert for a, _, f in some if a.finder != 'open')}; kernel {spread(f.kernel for a, _, f in some if a.finder != 'open')}")
    print(f"    M30 before the kernel: {spread(f.finding() for _, _, f in some)}")
    print(f"    M30 before the kernel, as a part of today: {spread(100 * f.finding() / t.total() for _, t, f in some)} %")


def by_class(rows: list[tuple[Answer, Stages, Stages]], over: Counter[str]) -> None:
    for c in CLASSES:
        table(c, [x for x in rows if x[0].group() == c], over[c])


def cold(out: Path, known: dict[str, dict[str, Answer]]) -> dict[str, list[tuple[Answer, Stages, Stages]]]:
    runs: dict[tuple[str, str, str], dict[str, list[tuple[Stages, float, int]]]] = defaultdict(lambda: defaultdict(list))
    over: dict[str, set[tuple[str, str, str]]] = defaultdict(set)
    deep: dict[str, set[tuple[str, str, str]]] = defaultdict(set)
    for line in (out / "cold.tsv").open():
        group, source, key, _, plan, answer, _, *rest = line.rstrip("\n").split("\t")
        if answer == "over":
            over[plan].add((group, source, key))
        elif answer == "deep":
            deep[plan].add((group, source, key))
        else:
            a = known[source][key]
            expected = "open" if plan == "none" else a.today if plan == "today" or a.finder == "open" else a.finder
            assert answer == expected, line
            runs[group, source, key][plan].append((stages(rest[:7]), 1000 * float(rest[7]), int(rest[8])))
    result: dict[str, list[tuple[Answer, Stages, Stages]]] = {}
    for group in ("sample", "draw"):
        rows, late = [], Counter[str]()
        for k, r in runs.items():
            if k[0] != group:
                continue
            a = known[k[1]][k[2]]
            if any(k in some[p] for some in (over, deep) for p in PLANS):
                late[a.group()] += 1
            else:
                rows.append((a, middle([s for s, _, _ in r["today"]]), middle([s for s, _, _ in r["first"]])))
        result[group] = rows
        print(f"\n== cold, the {group}: {len(rows) + sum(late.values())} requests")
        for what, stopped in (("stopped after 120 s", over), ("the recursion depth of `#logic_neg_show` isn't enough", deep)):
            for p in PLANS:
                there = sorted(k for k in stopped[p] if k[0] == group)
                print(f"  {what}, `{p}`: {len(there)}, by class {dict(Counter(known[k[1]][k[2]].group() for k in there))}: {[k[2] for k in there]}")
        other = [middle([s for s, _, _ in runs[k]["first"]]).total() for k in over["today"] | deep["today"] if k[0] == group and runs[k]["first"]]
        print(f"  where `today` had no end and `first` had ({len(other)}), `first` took, ms: {spread(other)}")
        by_class(rows, late)
        some = {k: r for k, r in runs.items() if k[0] == group}
        empty = {k: median(kb for _, _, kb in r["none"]) for k, r in some.items()}
        print("  whole process, seconds: " + "; ".join(f"{p} {spread(median(ms for _, ms, _ in r[p]) / 1000 for r in some.values() if r[p])}" for p in ("none", "today", "first")))
        print("  peak memory beyond the empty process, MB: "
              + "; ".join(f"{p} {spread((median(kb for _, _, kb in r[p]) - empty[k]) / 1024 for k, r in some.items() if r[p])}" for p in ("today", "first")))
    return result


def warm(out: Path, known: dict[str, Answer]) -> list[tuple[Answer, Stages, Stages]]:
    runs: dict[str, dict[str, list[Stages]]] = defaultdict(lambda: defaultdict(list))
    for line in (out / "warm.tsv").open():
        _, key, plan, _, _, *rest = line.rstrip("\n").split("\t")
        runs[key][plan].append(stages(rest))
    rows = [(known[k], middle(r["today"]), middle(r["first"])) for k, r in runs.items()]
    print(f"\n== warm, client: {len(rows)} requests, one process")
    by_class(rows, Counter())
    table("with choices", [x for x in rows if int(x[0].alternatives) > 1])
    table("own checker or hints", [x for x in rows if x[0].checker != "library"])
    whole = [(plans(a, t, f).after, middle(runs[a.key]["after"]).total()) for a, t, f in rows]
    print(f"  `after` run whole against its sum, percent of the sum, median / 95% / most: {spread(100 * w / s for s, w in whole)}; the least {min(100 * w / s for s, w in whole):.3g}")
    shown: dict[str, list[float]] = defaultdict(list)
    for line in (out / "show.tsv").open():
        _, key, us = line.split("\t")
        shown[key].append(int(us) / 1000)
    print(f"  `#logic_neg_show` itself on {len(shown)} of them, milliseconds")
    for c in CLASSES:
        some = [(median(shown[a.key]), plans(a, t, f)) for a, t, f in rows if a.group() == c and a.key in shown]
        if some:
            print(f"    {c} ({len(some)}): {spread(s for s, _ in some)}; as a multiple of `today`: {spread(s / p.today for s, p in some)}; `first`: {spread(p.first for _, p in some)}")
    return rows


def challenge(out: Path) -> None:
    print("\n== challenge")
    lines = []
    for family in FAMILIES:
        for kind in ("sum", "near"):
            rows = [line.rstrip("\n").split("\t") for line in (out / f"{family}-{kind}.challenge").open()]
            lines += [r for r in rows if r[1] == "open" and r[5] not in ("open", "-")]
            asked = [r for r in rows if r[5] != "-"]
            print(f"  {family}-{kind} ({len(rows)}): M30 {dict(Counter(' '.join(r[1:3]) for r in rows))}; M27 on {len(asked)}: {dict(Counter(' '.join(r[5:7]) for r in asked))}")
            print(f"    compiled, ms: M30 {spread(int(r[4]) / 1e6 for r in rows)}; M27 {spread(int(r[7]) / 1e6 for r in asked)}; most simplex steps {max(int(r[3].split('/')[1]) for r in rows)}")
    print(f"  requests that only M27 answers: {len(lines)}")
    (out / "only-m27.tsv").write_text("".join("\t".join(r) + "\n" for r in lines))
    print("  the slowest for M30, as commands (ms)")
    for line in (out / "worst.tsv").open():
        family, key, plan, answer, _, *rest = line.rstrip("\n").split("\t")
        s = stages(rest[:7])
        print(f"    {family} {key} {plan}: " + ("over 120 s" if answer == "over" else "recursion depth" if answer == "deep" else f"{answer}, {s.total():.0f}; M30's search {s.search:.0f}, today's reading {s.read:.0f}, kernel {s.kernel:.0f}")
              + f"; {int(rest[8]) // 1024} MB")


def decide(rows: list[tuple[Answer, Stages, Stages]], client: list[tuple[Answer, Stages, Stages]]) -> None:
    print("\n== the rule")
    ps = [(a, plans(a, t, f), f.finding(), t.total()) for a, t, f in rows]
    gain = [(p.today - p.after) / p.today for a, p, _, _ in ps if a.group() == "only M30"]
    stops = [100 * f / t for a, _, f, t in ps if a.group() == "neither, eligible"]
    refused = [(100 * f / t, f) for a, _, f, t in ps if a.group() == "neither, not eligible"]
    print(f"  2. `after`, open requests that M30 answers ({len(gain)}): median saving {100 * median(gain):.3g} % of today")
    print(f"     where M30 stops ({len(stops)}): loss {spread(stops)} %; where it isn't eligible ({len(refused)}): {spread(x for x, _ in refused)} %, in ms {spread(x for _, x in refused)}")
    both = [plans(a, t, f) for a, t, f in client if a.group() == "both answer"]
    print(f"  3. `first`, client requests that both answer ({len(both)}): saved against `after`, ms, median {median(p.after - p.first for p in both):.3g}; {sum(p.after < p.first for p in both)} are slower")


def main() -> None:
    out = Path(sys.argv[1])
    known = {s: answers(out, s) for s in SETS}
    for s in SETS:
        report_answers(s, known[s])
    client = warm(out, known["client"])
    rows = cold(out, known)
    challenge(out)
    decide(rows["sample"] + rows["draw"], client)


if __name__ == "__main__":
    main()
