#!/usr/bin/env python3
"""The work of a build and the speed of its machine, from the job's log (step I23.2, doc/TASK-I23.md Y5, Y6).

Lake writes beside each module how long it took. Their sum is the build's seconds of work, whatever the number of cores.
Two builds of the same modules take different sums on different machines, by up to a half (doc/reports/REPORT-I21.md
section 5). The ratio over the modules that both compiled is the speed factor: above 1, the second machine was slower.
It is given with the number of common modules, and not at all for fewer than `ENOUGH_MODULES`.

Which figure decides is said beforehand (Y6): the clock at the last required check, for whether people wait less; the
seconds of work, for whether a change is to blame.

Usage:
    scripts/build_work.py [--repo OWNER/NAME] [--before MODULE] JOB JOB
    scripts/build_work.py --self-test

JOB is the number of a job, whose log is read from GitHub with `gh`. `--before`: count only the modules that ended before
the second build started MODULE, so that a module that only the second has isn't itself the cause of the factor.
scripts/merge-log.py uses the same functions for its table of landings.
"""
from __future__ import annotations

import argparse
import functools
import re
import subprocess
import sys
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from datetime import datetime, timedelta
from typing import Final

ENOUGH_MODULES: Final = 100

BUILT: Final = re.compile(r"(?P<at>\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d(?:\.\d{1,6})?)\d*Z \S+ \[\d+/\d+\] Built (?P<name>\S+)"
                          r"(?: \((?P<time>\d+(?:\.\d+)?)(?P<unit>ms|s)\))?\s*")


@dataclass(frozen=True)
class Module:
    """One compilation: when it ended and the seconds it took (none is written for a very short one)."""
    name: str
    ended: datetime
    seconds: float

    @property
    def started(self) -> datetime:
        return self.ended - timedelta(seconds=self.seconds)


@dataclass(frozen=True)
class Work:
    """What a job compiled, in the order of its log. A raced build may compile a module twice (I12 L5)."""
    built: tuple[Module, ...]

    @property
    def seconds(self) -> float:
        return sum(m.seconds for m in self.built)

    @property
    def last(self) -> Mapping[str, Module]:
        return {m.name: m for m in self.built}


@dataclass(frozen=True)
class Speed:
    """The seconds that the common modules took in either build. A factor exists only for enough of them."""
    common: int
    first_s: float
    second_s: float

    @property
    def factor(self) -> float | None:
        return self.second_s / self.first_s if self.common >= ENOUGH_MODULES and self.first_s > 0 else None


def parse(log: str) -> Work:
    found = (BUILT.fullmatch(line) for line in log.splitlines())
    return Work(tuple(Module(m["name"], datetime.fromisoformat(m["at"]),
                             float(m["time"] or 0) / (1000 if m["unit"] == "ms" else 1)) for m in found if m is not None))


def speed(first: Work, second: Work, before: str | None = None) -> Speed:
    """`before`: a module of the second build; only what had ended when it started counts."""
    a, b = first.last, second.last
    if before is not None and before not in b:
        raise ValueError(f"the second build didn't compile {before}")
    common = [n for n in a.keys() & b.keys() if before is None or b[n].ended < b[before].started]
    return Speed(len(common), sum(a[n].seconds for n in sorted(common)), sum(b[n].seconds for n in sorted(common)))


@functools.lru_cache(maxsize=None)
def log_of(repo: str, job: int) -> str:
    """The job's log; empty when GitHub no longer has it."""
    return subprocess.run(["gh", "api", f"repos/{repo}/actions/jobs/{job}/logs"], capture_output=True, text=True, check=False).stdout


@dataclass(frozen=True)
class Build:
    """The build of one landing. The clock's figures are in seconds; None where the job or its log is missing."""
    label: str
    verdict_s: float | None    # from the start of the run to the last required check
    before_s: float | None     # until the build job began: the runner, and the jobs before it
    step_s: float | None       # its `Build` step
    after_s: float | None      # from the build job's end to the last required check: other jobs
    work: Work | None          # None: no build, or its log is gone


def reference(builds: Sequence[Build]) -> Build | None:
    """The build that compiled most modules, the earliest of equals: it has most in common with the others."""
    with_work = [b for b in builds if b.work is not None and b.work.built]
    return max(with_work, key=lambda b: 0 if b.work is None else len(b.work.last), default=None)


def table(builds: Sequence[Build]) -> list[str]:
    base = reference(builds)
    if base is None or base.work is None:
        return ["", "Work: no build among these landings has a log."]

    def s(x: float | None) -> str:
        return "-" if x is None else f"{x:.0f}"
    lines = ["", f"| work of the landing's build | run's start to the last required check, s | before the build job, s | `Build` step, s | "
             f"after the build job, s | modules compiled | seconds of work | modules in common with {base.label} | speed factor | "
             "work at that machine's speed, s |", "|" + "---|" * 10]
    for b in builds:
        head = f"| {b.label} | {s(b.verdict_s)} | {s(b.before_s)} | {s(b.step_s)} | {s(b.after_s)} | "
        if b.work is None:
            lines.append(head + "- | - | - | - | - |")
            continue
        v = speed(base.work, b.work)
        lines.append(head + f"{len(b.work.last)} | {b.work.seconds:.0f} | {v.common} | "
                     + ("- | - |" if v.factor is None else f"{v.factor:.2f} | {b.work.seconds / v.factor:.0f} |"))
    lines += ["", f"The speed factor is the ratio of the seconds that the modules in common with {base.label} took, above 1 for a slower machine; "
              f"none is given for fewer than {ENOUGH_MODULES}. Whether people wait less is read from the clock at the last required check; "
              "whether a change is to blame, from the seconds of work (I23 Y5, Y6)."]
    return lines


def self_test() -> int:
    def line(name: str, at: str, took: str) -> str:
        return f"2026-12-23T22:{at}.4607842Z ✔ [1/384] Built {name}{took}"
    w = parse("\n".join([line("A", "25:43", " (372ms)"), line("B", "26:00", " (2.5s)"), line("C", "26:01", " (82s)"), line("D:c.o", "26:01", ""),
                         "2026-12-23T22:26:02.1Z ✔ [2/384] Replayed E", "2026-12-23T22:26:02.1Z the text Built F (3s)"]))
    assert [m.name for m in w.built] == ["A", "B", "C", "D:c.o"] and abs(w.seconds - 84.872) < 1e-9, w
    assert w.last["B"].started < w.last["B"].ended and w.last["C"].started < w.last["A"].started

    def many(n: int, each: float, more: Sequence[Module] = ()) -> Work:
        t = datetime(2026, 12, 23, 22, 0)
        return Work(tuple(Module(f"M{i}", t + timedelta(seconds=i), each) for i in range(n)) + tuple(more))
    # Y5: a factor from 100 common modules on, and none for 99, nor for the edit of a test (T5: five).
    assert speed(many(300, 2), many(100, 3)) == Speed(100, 200, 300) and speed(many(300, 2), many(100, 3)).factor == 1.5
    assert speed(many(300, 2), many(99, 3)).factor is None and speed(many(5, 2), many(5, 3)).factor is None
    assert speed(many(300, 0), many(300, 0)).factor is None, "no seconds, no ratio"
    # What ended after the module began isn't counted; of a module compiled twice, the last time is compared and both are work.
    late = many(300, 3, [Module("Late", datetime(2026, 12, 23, 22, 3, 30), 10)])
    assert speed(many(300, 2), late, "Late").common == 200 and speed(many(300, 2), late).common == 300
    try:
        speed(late, many(300, 2), "Late")
    except ValueError:
        pass
    else:
        raise AssertionError("a module that the second build doesn't have was accepted")
    twice = Work((Module("M0", datetime(2026, 12, 23, 22, 0), 5), *many(100, 3).built))
    assert twice.seconds == 305 and speed(many(100, 2), twice).factor == 1.5
    # The table: the largest build is the reference, and a slow machine doesn't look like more work.
    text = "\n".join(table([Build("1", 900, 20, 600, 40, many(150, 3)), Build("2", 700, 20, 500, 40, many(300, 2)),
                            Build("3", 300, 20, 60, 90, many(5, 9)), Build("4", 60, None, None, None, None)]))
    assert "in common with 2 |" in text and "| 1 | 900 | 20 | 600 | 40 | 150 | 450 | 150 | 1.50 | 300 |" in text, text
    assert "| 2 | 700 | 20 | 500 | 40 | 300 | 600 | 300 | 1.00 | 600 |" in text and "| 3 | 300 | 20 | 60 | 90 | 5 | 45 | 5 | - | - |" in text, text
    assert "| 4 | 60 | - | - | - | - | - | - | - | - |" in text and "no build" in table([])[1], text
    print("build_work: self-test passed (log lines, factor and its least number of modules, cut-off, table)")
    return 0


def main(argv: list[str]) -> int:
    if argv == ["--self-test"]:
        return self_test()
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--repo", default="trbarbour/cleap")
    ap.add_argument("--before", metavar="MODULE")
    ap.add_argument("jobs", nargs=2, type=int, metavar="JOB")
    try:
        args = ap.parse_args(argv)
    except SystemExit as e:
        return 2 if e.code else 0
    first, second = (parse(log_of(args.repo, j)) for j in args.jobs)
    if not first.built or not second.built:
        print("build_work: a job compiled nothing, or its log is gone", file=sys.stderr)
        return 1
    try:
        v = speed(first, second, args.before)
    except ValueError as e:
        print(f"build_work: {e}", file=sys.stderr)
        return 2
    said = f"no factor for fewer than {ENOUGH_MODULES}" if v.factor is None else f"speed factor {v.factor:.2f}"
    print(f"{v.common} modules in common: {v.first_s:.0f} s and {v.second_s:.0f} s; {said}. Work in all: {first.seconds:.0f} s and {second.seconds:.0f} s.")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
