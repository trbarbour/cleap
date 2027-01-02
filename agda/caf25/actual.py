#!/usr/bin/env python3
"""The Agda check in CI since CAF24, against its forecast; waiting for a machine apart from running (step CAF25; doc/reports/REPORT-CAF25.md)

    actual.py runs      each new run, and how the jobs that say nothing for long did
    actual.py against   the new runs beside CAF24's: observed, and what its forecast says for trees of this size
    actual.py read DIR  makes recorded/{runs,jobs,shards,others}.tsv from what caf17/collect.sh put into DIR

CAF24's own functions on new records. A run that CAF24 has counted already doesn't count again. Exit codes: 0 as expected, 1 not, 2 no verdict.
"""
from __future__ import annotations

import argparse
import sys
from collections import Counter
from collections.abc import Callable, Mapping
from pathlib import Path
from statistics import fmean
from typing import Final
from unittest.mock import patch as replaced

HERE: Final = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(HERE.parent / "caf24"))
import watch  # noqa: E402  (first: it knows where the other steps' modules are)
import eleven  # noqa: E402
import ends  # noqa: E402
import limit  # noqa: E402
import split  # noqa: E402
from ends import NoVerdict, Run, need  # noqa: E402
from share import Luck, clocks  # noqa: E402
from shards import Seen, first  # noqa: E402

FILES: Final = 3900
QUIET: Final = ("routes", "clients", "generator")


def usable() -> tuple[list[Run], list[Seen], list[Seen]]:
    """All runs of the new records, those of them that CAF24 didn't have, and CAF24's."""
    old = watch.usable(watch.records()[1])
    with replaced.object(watch, "RECORDED", HERE / "recorded"):
        runs, seen = watch.records()
    had = {x.run.run for x in old}
    new = [x for x in watch.usable(seen) if x.run.run not in had]
    need(bool(new), "no new run")
    return runs, new, old


def quiet(x: Seen, part: str) -> int:
    return next(j.seconds for j in first(x.run).jobs if j.name == f"agda ({part})")


def longest(x: Seen) -> int:
    return max(j.seconds for j in first(x.run).jobs if j.study)


def share(x: Seen) -> int:
    return max(j.seconds for j in watch.roots_of(first(x.run)).values())


def waited(x: Seen) -> int:
    run = first(x.run)
    return max(ends.wait(run, j) for j in watch.agda_of(run))


def show_runs() -> int:
    runs, new, _ = usable()
    with replaced.object(watch, "RECORDED", HERE / "recorded"):
        more = watch.others()
    print("run\tsort\tfiles\tlongest wait for a machine\tlongest study job\tlongest share\troutes\tclients\tgenerator\tverdict after\tother Agda runs at the time")
    for x in new:
        n = watch.line(x, runs, more)
        print("\t".join(map(str, (x.run.run, x.run.source, f"{x.size:,}", n.waited, f"{n.study[1]:,}", f"{max(n.roots):,}", *(quiet(x, p) for p in QUIET), n.verdict, n.others))))
    over = [x.run.run for x in new if x.size >= FILES or max(longest(x), share(x)) >= watch.SLOW]
    print(f"at {FILES:,} files, or with a study job or share of {watch.SLOW:,} s: {', '.join(over) or 'none'}; started again: {sum(x.run.attempts > 1 for x in new)}")
    return 0


def against() -> int:
    _, new, old = usable()
    print("runs\tfiles\tlongest study job\tlongest share\troutes\tclients\tgenerator\tlongest wait for a machine")
    for name, xs in ((f"CAF24's {len(old)}", old), ("of them from 3,600 files on", [x for x in old if x.size >= 3600]), (f"{len(new)} new", new)):
        print("\t".join([name, *(watch.middle(v) for v in ([x.size for x in xs], [longest(x) for x in xs], [share(x) for x in xs], *([quiet(x, p) for x in xs] for p in QUIET), [waited(x) for x in xs]))]))
    model = eleven.model()
    base = eleven.files_at(watch.AFTER)
    size = 20 * fmean(n for g, n in base.items() if g.startswith(watch.NEWEST))
    worst = max(longest(x) for x in new)
    print(f"\nforecast of the longest study job, from\tfiles\tmedian\tnine tenths\t{watch.SLOW:,} s or more\tthe {worst:,} s of a new run, or more")
    for name, xs in (("CAF24's runs", old), ("those and the new ones", [*old, *new])):
        errors = tuple(sorted(eleven.study_jobs(x)[n] / model.said(s) for x in xs for n, s in x.shards.items()))
        luck = Luck(tuple(sorted(s.sources for x in xs for s in x.shards.values())), errors, 30, model.rest)
        for later in range(3):
            groups = [*base, *limit.rounds(watch.LAST, later)]
            c = clocks(split.deal(groups, watch.STUDIES), {g: model.seconds.get(g, model.new) for g in groups}, watch.STUDIES)
            print(f"{name}\t{sum(base.values()) + later * size:,.0f}\t{luck.longest(c, 0.5):,}\t{luck.longest(c, 0.9):,}\t{1 - luck.in_time(c, watch.SLOW):.1%}\t{1 - luck.in_time(c, worst):.1%}")
    jobs = Counter(max(eleven.study_jobs(x).items(), key=lambda p: p[1])[0] for x in new)
    print("longest study job of a new run: " + ", ".join(f"{n[6:-1]} {k}" for n, k in jobs.most_common()))
    late = [x for x in (*old, *new) if x.size >= 3600]
    times = {n: sorted(eleven.study_jobs(x)[n] for x in late) for n in late[0].shards}
    name, most = max(times.items(), key=lambda p: p[1][-1])
    same = len({(x.shards[name].files, x.shards[name].groups) for x in late}) == 1
    print(f"{name}, {len(late)} runs from 3,600 files on, {'always the same directories' if same else 'not always the same directories'}: {watch.middle(most)} s")
    for what, xs in (("CAF24's", old), ("the new", new)):
        shares = Counter(max(watch.roots_of(x.run).values(), key=lambda j: j.seconds).name for x in xs)
        print(f"longest share of {what} runs: " + ", ".join(f"{n} {k}" for n, k in sorted(shares.items())))
    return 0


def read(place: Path) -> int:
    (HERE / "recorded").mkdir(exist_ok=True)
    with replaced.object(watch, "RECORDED", HERE / "recorded"):
        return watch.read(place)


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="command", required=True)
    commands: Mapping[str, Callable[[], int]] = {"runs": show_runs, "against": against}
    for c in commands:
        sub.add_parser(c)
    sub.add_parser("read").add_argument("place", type=Path)
    args = ap.parse_args()
    try:
        return read(args.place) if args.command == "read" else commands[args.command]()
    except NoVerdict as e:
        print(f"no verdict: {e}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
