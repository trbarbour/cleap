#!/usr/bin/env python3
"""Three or five study jobs, compared offline from old records (step CAF14; doc/reports/REPORT-CAF14.md).

    split.py rules            the model on small cases with known answers, and faults that it must refuse
    split.py landed           the checked-in script's own dealing at BASE: against the model, and against GitHub's jobs
    split.py replay           the clock of the model against the 24 recorded jobs
    split.py compare          three jobs against five: as it is, and with directories added, removed, or one heavy one
    split.py read DIR JOBS    makes recorded/*.tsv from the raw logs, DIR/<run>-<part>.log, and GitHub's list of the jobs

Nothing here runs Agda, asks GitHub or changes a file outside recorded/. Exit codes: 0 as expected, 1 not, 2 no verdict.
"""
from __future__ import annotations

import argparse
import csv
import re
import statistics
import subprocess
import sys
from collections import Counter
from collections.abc import Callable, Iterable, Mapping, Sequence
from dataclasses import dataclass
from datetime import datetime
from functools import cache
from pathlib import Path
from typing import Final, NewType

HERE: Final = Path(__file__).resolve().parent
REPO: Final = HERE.parent.parent
RECORDED: Final = HERE / "recorded"
BASE: Final = "d4b040b4e08da41f331411834f5893cb8300a5ec"        # the study that is dealt
MEASURED: Final = "a5558f9c4fc1f028983c2952829f9404ea8a0f84"    # the study whose modules CAF12 measured
WHOLE: Final = REPO / "agda/caf12/recorded/whole.tsv"
WORKERS: Final = 4              # of GitHub's machine for a public repository: `check_groups` runs as many groups at once
LIMIT: Final = 1800.0           # seconds for a job
MACHINE: Final = 16000.0        # MB of that machine
BESIDE: Final = "."             # the group of the files beside the directories; part `modules` has it

Group = NewType("Group", str)
Job = NewType("Job", int)       # 0 is studies1
Dealing = Mapping[Group, Job]


class NoVerdict(Exception):
    pass


def need(condition: bool, what: str) -> None:
    if not condition:
        raise NoVerdict(what)


# --- The dealing -------------------------------------------------------------------------------------------------------

def group_of(path: str) -> Group:
    rest = path.removeprefix("clients/").removeprefix("test/refused/")
    return Group(rest.split("/")[0] if "/" in rest else BESIDE)


def deal(groups: Iterable[Group], jobs: int) -> Dealing:
    """In turn, in the order of the names' bytes, as `deal` in agda/scripts/check.sh."""
    need(jobs > 0, "no job to deal to")
    return {g: Job(i % jobs) for i, g in enumerate(sorted(set(groups) - {Group(BESIDE)}, key=lambda g: g.encode()))}


def coverage(eligible: Sequence[str], checked: Sequence[Sequence[str]]) -> list[str]:
    """What is wrong if these are the files that the jobs checked. Each eligible file belongs to exactly one job, once."""
    count = Counter(f for job in checked for f in job)
    return ([f"twice: {f}" for f in sorted(count) if count[f] > 1] + [f"left out: {f}" for f in sorted(set(eligible) - set(count))]
            + [f"not of the study: {f}" for f in sorted(set(count) - set(eligible))])


def moved(files: Mapping[Group, int], old: Dealing, new: Dealing) -> int:
    """How many files that both have change their job."""
    return sum(files[g] for g in old if g in new and old[g] != new[g])


# --- The clock and the memory of one job --------------------------------------------------------------------------------

@dataclass(frozen=True)
class Run:
    group: Group
    begin: float
    end: float


def schedule(order: Sequence[Group], seconds: Mapping[Group, float], workers: int = WORKERS) -> tuple[Run, ...]:
    """`xargs -P`: the next group starts as soon as one ends."""
    free, runs = [0.0] * workers, list[Run]()
    for g in order:
        begin = min(free)
        free[free.index(begin)] = begin + seconds[g]
        runs.append(Run(g, begin, begin + seconds[g]))
    return tuple(runs)


@dataclass(frozen=True)
class Heard:
    """What a log says of a group: when it first and last named a module that it starts to check."""
    group: Group
    first: float
    last: float


@dataclass(frozen=True)
class Reading:
    """A log doesn't say when a group ends, and these are the two things that it leaves open.

    When a group starts, one of the four before it has ended, and not one that names a module later. Often several are left:
    it was the one silent for longest, or the one silent for the shortest time. And the last four groups end somewhere between
    their last word (0) and the end of all groups (1)."""
    longest_silent: bool
    final: float


MIDDLE: Final = Reading(True, 0.5)
EXTREMES: Final = tuple(Reading(silent, final) for silent in (True, False) for final in (0.0, 1.0))


def ends(heard: Sequence[Heard], finish: float, reading: Reading, workers: int = WORKERS) -> tuple[Run, ...]:
    """The groups' times, by one reading of the log. `heard` is in the order in which the job took the groups."""
    starts = [h.first for h in heard]
    for i in range(len(starts) - 2, -1, -1):        # a later group can speak first, but none starts before an earlier one
        starts[i] = min(starts[i], starts[i + 1])
    last = {h.group: h.last for h in heard}
    end, running = dict[Group, float](), list[Group]()
    for h, start in zip(heard, starts, strict=True):
        if len(running) == workers:
            silent = [r for r in running if last[r] <= start]
            need(bool(silent), f"{h.group} starts while {workers} others are still at work")
            over = (min if reading.longest_silent else max)(silent, key=lambda r: last[r])
            running.remove(over)
            end[over] = start
        running.append(h.group)
    for r in running:
        end[r] = last[r] + reading.final * (finish - last[r])
    return tuple(Run(h.group, start, end[h.group]) for h, start in zip(heard, starts, strict=True))


@dataclass(frozen=True)
class Known:
    mb: float


@dataclass(frozen=True)
class Unknown:
    why: str


Peak = Known | Unknown


@dataclass(frozen=True)
class Memory:
    """MB, of the groups whose peak is known, and how many aren't: each figure is `at least` if any is unknown."""
    alone: float        # the largest single process
    together: float     # the largest sum of the peaks of groups that run at the same time in the schedule
    any_order: float    # the largest sum of as many groups as there are workers: no order can need more
    unknown: int


def memory(runs: Sequence[Run], peaks: Mapping[Group, Peak], workers: int = WORKERS) -> Memory:
    known = {r.group: p.mb for r in runs if isinstance(p := peaks[r.group], Known)}
    at_starts = [sum(known.get(r.group, 0.0) for r in runs if r.begin <= start.begin < r.end) for start in runs]
    return Memory(max(known.values(), default=0.0), max(at_starts, default=0.0), sum(sorted(known.values(), reverse=True)[:workers]),
                  len(runs) - len(known))


# --- The study and the script at BASE ------------------------------------------------------------------------------------

def git(*args: str) -> str:
    r = subprocess.run(["git", "-C", str(REPO), *args], capture_output=True, text=True)
    need(r.returncode == 0, r.stderr.strip())
    return r.stdout


def blobs(revision: str) -> dict[str, str]:
    """The Agda files under agda/, relative to it, with git's names of their contents."""
    found = dict[str, str]()
    for line in git("ls-tree", "-r", revision, "agda/src", "agda/clients", "agda/test/refused").splitlines():
        what, path = line.split("\t")
        if re.search(r"\.(agda|lagda|lagda\.[^/]*)$", path):
            found[path.removeprefix("agda/")] = what.split()[2]
    return found


def eligible(files: Iterable[str]) -> list[str]:
    """Those that the groups check: `grouped` in the script."""
    return sorted(f for f in files if f.startswith(("clients/", "test/refused/")) and not f.startswith("clients/main/"))


SCRIPT_PARTS: Final = (r"^STUDIES=\(.*?\)", r"^PARTS=\(.*?\)", r"^grouped\(\) .*$", r"^group_of\(\) .*$", r"^declare -A part_of=\(\)$", r"^deal\(\) \{\n(?:.*\n)*?\}$")


@cache
def routing() -> str:
    """The lines of the checked-in script that deal, as they are."""
    text, found = git("show", f"{BASE}:agda/scripts/check.sh"), list[str]()
    for part in SCRIPT_PARTS:
        hits = re.findall(part, text, re.M)
        need(len(hits) == 1, f"expected once in the script, found {len(hits)} times: {part}")
        found.append(hits[0])
    return "\n".join(found)


def script_deals(files: Sequence[str], jobs: int | None = None) -> tuple[dict[str, str], tuple[Group, ...]]:
    """The script's own functions on a list of files: each file's part, and the order in which a job takes its groups.
    `jobs` replaces the number of names in STUDIES, and nothing else."""
    lines = routing()
    if jobs is not None:
        names = " ".join(f"studies{j + 1}" for j in range(jobs))
        lines = re.sub(r"^STUDIES=\(.*?\)", f"STUDIES=({names})", lines, flags=re.M)
        lines = re.sub(r"^PARTS=\(.*?\)", f"PARTS=(modules {names})", lines, flags=re.M)
    program = f"""set -euo pipefail; fail() {{ echo "$*" >&2; exit 1; }}
mapfile -t listed; agda_files() {{ printf '%s\\n' "${{listed[@]}}" | grep "^$1/" || true; }}
{lines}
deal; for g in "${{!part_of[@]}}"; do printf 'order\\t%s\\n' "$g"; done
grouped | while IFS= read -r f; do printf '%s\\t%s\\n' "$f" "${{part_of[$(group_of "$f")]}}"; done"""
    r = subprocess.run(["bash", "-c", program], input="".join(f + "\n" for f in files), capture_output=True, text=True)
    need(r.returncode == 0, f"the script's functions fail: {r.stderr.strip()}")
    rows = [line.split("\t") for line in r.stdout.splitlines()]
    order = tuple(Group(b) for a, b in rows if a == "order" and b != BESIDE)
    parts = [(a, b) for a, b in rows if a != "order"]
    need(len(dict(parts)) == len(parts), "the script gives a file twice")
    return dict(parts), order


@cache
def order_of(groups: frozenset[Group]) -> tuple[Group, ...]:
    """The order in which bash lists the keys of an array, which is that in which each job takes its groups."""
    names = sorted(groups, key=lambda g: g.encode())
    r = subprocess.run(["bash", "-c", 'declare -A a=(); for g; do a[$g]=x; done; printf "%s\\n" "${!a[@]}"', "bash", *names, BESIDE], capture_output=True, text=True, check=True)
    return tuple(Group(g) for g in r.stdout.split() if g != BESIDE)


# --- The records ---------------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Record:
    """One job of a change that landed. Without `success` its times are unknown."""
    run: str
    tested: str         # the commit of main that has what this run tested
    part: str
    result: str
    seconds: float      # of the whole job
    finish: float       # of the groups, counted from the first one's start as the times of `heard` are
    heard: tuple[Heard, ...]

    def runs(self, reading: Reading) -> tuple[Run, ...]:
        return ends(self.heard, self.finish, reading)


def rows(path: Path) -> list[dict[str, str]]:
    with path.open(encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f, delimiter="\t"))


def records() -> list[Record]:
    heard: dict[tuple[str, str], list[Heard]] = {}
    for r in rows(RECORDED / "groups.tsv"):
        heard.setdefault((r["run"], r["part"]), []).append(Heard(Group(r["group"]), float(r["first"]), float(r["last"])))
    return [Record(r["run"], r["tested"], r["part"], r["result"], float(r["seconds"]), float(r["finish"]), tuple(heard.get((r["run"], r["part"]), ())))
            for r in rows(RECORDED / "jobs.tsv")]


Seconds = Mapping[Group, float]


def medians(samples: Iterable[tuple[Group, float]]) -> Seconds:
    found = dict[Group, list[float]]()
    for g, s in samples:
        found.setdefault(g, []).append(s)
    return {g: statistics.median(s) for g, s in found.items()}


@cache
def group_ids(revision: str) -> Mapping[Group, frozenset[tuple[str, str]]]:
    found = dict[Group, set[tuple[str, str]]]()
    for f, blob in blobs(revision).items():
        if f in eligible([f]):
            found.setdefault(group_of(f), set()).add((f, blob))
    return {g: frozenset(s) for g, s in found.items()}


def samples(jobs: Iterable[Record], reading: Reading) -> list[tuple[Group, float]]:
    """A group's times count only from jobs that succeeded, and where its files were those of BASE."""
    now = group_ids(BASE)
    return [(r.group, r.end - r.begin) for j in jobs if j.result == "success" for r in j.runs(reading) if group_ids(j.tested).get(r.group) == now.get(r.group)]


def beside(jobs: Iterable[Record]) -> float:
    """What a job needs beside its groups: checkout, toolchain, sources, and its own end."""
    return statistics.median(j.seconds - j.finish for j in jobs if j.result == "success")


def peaks() -> Mapping[Group, Peak]:
    """A group's largest process, from CAF12's measurements of single modules. A process checks its file and what this imports
    from other groups, so the largest module that the group checked, by Agda's own account, is a lower bound."""
    old, new = blobs(MEASURED), blobs(BASE)
    measured = {r["module"]: float(r["peak MB"]) for r in rows(WHOLE) if r["result"] == "accepted"}
    file_of = {f.split("/", 1)[1].removesuffix(".agda").replace("/", "."): f for f in new if f.startswith(("clients/", "src/"))}
    checked = {Group(r["group"]): r["modules"].split() for r in rows(RECORDED / "checked.tsv")}
    found = dict[Group, Peak]()
    for g, modules in checked.items():
        missing = [m for m in modules if m not in measured or old.get(file_of[m]) != new[file_of[m]]]
        own = [m for m in modules if group_of(file_of[m]) == g]
        found[g] = Unknown(f"{len(missing)} of {len(modules)} modules not measured") if set(missing) & set(own) else Known(max(measured[m] for m in modules if m not in missing))
    return found


# --- The comparison --------------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Study:
    files: Mapping[Group, int]
    seconds: Seconds
    peaks: Mapping[Group, Peak]
    beside: float

    def with_group(self, name: str, files: int, seconds: float, peak: Peak) -> Study:
        g = Group(name)
        need(g not in self.files, f"{g} exists")
        return Study({**self.files, g: files}, {**self.seconds, g: seconds}, {**self.peaks, g: peak}, self.beside)

    def without(self, g: Group) -> Study:
        return Study({k: v for k, v in self.files.items() if k != g}, {k: v for k, v in self.seconds.items() if k != g},
                     {k: v for k, v in self.peaks.items() if k != g}, self.beside)


@dataclass(frozen=True)
class Outcome:
    seconds: tuple[float, ...]      # of each job
    work: float                     # of all groups together
    memory: tuple[Memory, ...]

    @property
    def slowest(self) -> float:
        return max(self.seconds)

    @property
    def runner(self) -> float:
        return sum(self.seconds)

    @property
    def worst(self) -> Memory:
        """The largest figure of any job, each for itself."""
        return Memory(max(m.alone for m in self.memory), max(m.together for m in self.memory), max(m.any_order for m in self.memory), sum(m.unknown for m in self.memory))


def outcome(study: Study, jobs: int) -> Outcome:
    dealing, order = deal(study.files, jobs), order_of(frozenset(study.files))
    need(sorted(order) == sorted(dealing), "the order lists other groups than the dealing")
    runs = [schedule([g for g in order if dealing[g] == j], study.seconds) for j in range(jobs)]
    return Outcome(tuple(study.beside + max((r.end for r in rs), default=0.0) for rs in runs), sum(study.seconds.values()),
                   tuple(memory(rs, study.peaks) for rs in runs))


def landed_study(reading: Reading = MIDDLE) -> Study:
    jobs, files = records(), {g: len(ids) for g, ids in group_ids(BASE).items() if g != BESIDE}
    seconds = medians(samples(jobs, reading))
    need(set(seconds) == set(files), f"no time for {sorted(set(files) - set(seconds))}")
    return Study(files, seconds, peaks(), beside(jobs))


def places(study: Study) -> list[str]:
    """A new name for each place: before all others, and after each of them."""
    return ["AA"] + [g + "~" for g in sorted(study.files, key=lambda g: g.encode())]


def spread(values: Iterable[float]) -> str:
    v = sorted(values)
    return f"{v[0]:.0f} to {v[-1]:.0f}, median {statistics.median(v):.0f}"


NUMBERS: Final = (3, 5)


def compare() -> int:
    study = landed_study()
    known = sorted(p.mb for p in study.peaks.values() if isinstance(p, Known))
    typical, common = statistics.median(study.seconds.values()), round(statistics.median(study.files.values()))
    print(f"The study at {BASE[:8]}: {len(study.files)} groups, {sum(study.files.values())} files; their times are medians of the recorded runs, by the middle reading of the logs.")
    print(f"Beside the groups {study.beside:.0f} s in each job; the groups' work {sum(study.seconds.values()):.0f} s; a typical group {typical:.0f} s, {common} files.")
    print(f"Memory is known for {len(known)} groups, of the accepted files alone; it is unknown for {len(study.peaks) - len(known)}.\n")

    print("## As it is, seconds and MB")
    now = {k: outcome(study, k) for k in NUMBERS}
    print("jobs\teach job\tslowest\tall jobs together\tone process\ttogether in this order\tin any order")
    for k, o in now.items():
        print(f"{k}\t{' '.join(f'{s:.0f}' for s in o.seconds)}\t{o.slowest:.0f}\t{o.runner:.0f}\t{o.worst.alone:.0f}\t{o.worst.together:.0f}\t{o.worst.any_order:.0f}")
    print("\nBy the extreme readings of the logs:\njobs\tslowest\tall jobs together\ttogether in this order, MB")
    extremes = [landed_study(r) for r in EXTREMES]
    for k in NUMBERS:
        os = [outcome(s, k) for s in extremes]
        print(f"{k}\t{spread(o.slowest for o in os)}\t{spread(o.runner for o in os)}\t{spread(o.worst.together for o in os)}")
    print(f"From 3 to 5 jobs, {moved(study.files, deal(study.files, 3), deal(study.files, 5))} of {sum(study.files.values())} files get a job of another name.\n")

    def over(title: str, studies: Sequence[Study]) -> None:
        print(f"## {title}: {len(studies)} cases")
        print("jobs\tslowest\tall jobs together\tany order, MB\tcases over 16 GB\tthe same with 1.24 times the memory\tfiles that change their job")
        for k in NUMBERS:
            os = [outcome(s, k) for s in studies]
            print(f"{k}\t{spread(o.slowest for o in os)}\t{spread(o.runner for o in os)}\t{spread(o.worst.any_order for o in os)}\t{sum(o.worst.any_order > MACHINE for o in os)}\t{sum(1.24 * o.worst.any_order > MACHINE for o in os)}\t{spread(moved(study.files, deal(study.files, k), deal(s.files, k)) for s in studies)}")
        print()

    middling = Known(statistics.median(known))
    over("Synthetic: one typical directory more, at each place", [study.with_group(p, common, typical, middling) for p in places(study)])
    over("One directory less, each in turn", [study.without(g) for g in study.files])
    over("Synthetic: one heavy directory of 600 s and 6000 MB, at each place", [study.with_group(p, common, 600.0, Known(6000.0)) for p in places(study)])

    print("## Synthetic: typical directories added at the end")
    print("more\t" + "\t".join(f"slowest of {k}" for k in NUMBERS))
    grown, full = study, dict[int, int]()
    for n in range(0, 401):
        slow = {k: outcome(grown, k).slowest for k in NUMBERS}
        if n in (0, 10, 20, 40, 80, 160):
            print(f"{n}\t" + "\t".join(f"{slow[k]:.0f}" for k in NUMBERS))
        for k in NUMBERS:
            if slow[k] * SLOW > LIMIT:
                full.setdefault(k, n)
        if len(full) == len(NUMBERS):
            break
        grown = grown.with_group(f"ZZ{n:03}", common, typical, middling)
    print(f"On a machine that takes {SLOW} times as long, the slowest job passes {LIMIT:.0f} s with " + ", ".join(f"{full.get(k, 'over 400')} more ({k} jobs)" for k in NUMBERS) + ".\n")

    print("## If memory varies: the bound for any order, MB")
    tenth = Known(known[int(0.9 * len(known))])
    filled = Study(study.files, study.seconds, {g: p if isinstance(p, Known) else tenth for g, p in study.peaks.items()}, study.beside)
    print("jobs\tas measured\ttimes 1.24\ttimes 1.5\tfills 16 GB at\tsynthetic: each unknown group at " + f"{tenth.mb:.0f}")
    for k in NUMBERS:
        bound = now[k].worst.any_order
        print(f"{k}\t{bound:.0f}\t{1.24 * bound:.0f}\t{1.5 * bound:.0f}\ttimes {MACHINE / bound:.2f}\t{outcome(filled, k).worst.any_order:.0f}")
    top = sorted(((p.mb, g) for g, p in study.peaks.items() if isinstance(p, Known)), reverse=True)[:6]
    print("The largest: " + ", ".join(f"{g} {mb:.0f}" for mb, g in top) + f". The four largest in one job: {sum(mb for mb, _ in top[:4]):.0f}.")
    return 0


# --- The checks of the model -----------------------------------------------------------------------------------------------

SLOW: Final = 1.25      # no recorded job took more times what the model says: `replay` holds it


def report(checks: Iterable[tuple[str, bool]]) -> int:
    listed = list(checks)
    for what, ok in listed:
        print(f"{'ok  ' if ok else 'FAIL'}    {what}")
    print(f"{sum(ok for _, ok in listed)} of {len(listed)} as expected")
    return 0 if listed and all(ok for _, ok in listed) else 1


def landed() -> int:
    files = eligible(blobs(BASE))
    groups = {group_of(f) for f in files}
    checks = list[tuple[str, bool]]()
    for jobs in (None, *NUMBERS):
        parts, order = script_deals(files, jobs)
        k = 3 if jobs is None else jobs
        dealing = deal(groups, k)
        name = "the script as it is" if jobs is None else f"the script with {k} names in STUDIES"
        checks.append((f"{name}: the model's dealing, {len(files)} files", parts == {f: "modules" if group_of(f) == BESIDE else f"studies{dealing[group_of(f)] + 1}" for f in files}))
        jobs_files = [[f for f in files if parts[f] == p] for p in ("modules", *(f"studies{j + 1}" for j in range(k)))]
        checks.append((f"{name}: each file exactly once: {' + '.join(str(len(j)) for j in jobs_files)}", coverage(files, jobs_files) == []))
        checks.append((f"{name}: the order of its groups is the model's", order == order_of(frozenset(groups - {Group(BESIDE)}))))
    for r in records():
        if r.result != "success":
            continue
        here = {g for g in group_ids(r.tested) if g != BESIDE}
        want = [g for g in order_of(frozenset(here)) if deal(here, 3)[g] == int(r.part[-1]) - 1]
        checks.append((f"run {r.run}, {r.part}: GitHub's job took the model's {len(want)} groups, in its order", [x.group for x in r.heard] == want))
    return report(checks)


def replay() -> int:
    """Each job, predicted from the times of the other runs alone. If they lack one of its groups, there is no prediction."""
    jobs, ratios = [r for r in records() if r.result == "success"], list[float]()
    print("run\tpart\tseconds\tpredicted\tratio\tgroups without a time")
    for j in jobs:
        others = [o for o in jobs if o.run != j.run]
        times = medians((r.group, r.end - r.begin) for o in others for r in o.runs(MIDDLE))
        missing = [h.group for h in j.heard if h.group not in times]
        if missing:
            print(f"{j.run}\t{j.part}\t{j.seconds:.0f}\tunknown\tunknown\t{' '.join(missing)}")
            continue
        predicted = beside(others) + max(r.end for r in schedule([h.group for h in j.heard], times))
        ratios.append(j.seconds / predicted)
        print(f"{j.run}\t{j.part}\t{j.seconds:.0f}\t{predicted:.0f}\t{ratios[-1]:.2f}\tnone")
    print(f"ratio of {len(ratios)} jobs: {min(ratios):.2f} to {max(ratios):.2f}, median {statistics.median(ratios):.2f}")
    return report([(f"no job took more than {SLOW} times what the model says", max(ratios) <= SLOW), ("the model is right within 5% at the median", abs(statistics.median(ratios) - 1) <= 0.05)])


def refuses(act: Callable[[], object]) -> bool:
    try:
        act()
    except NoVerdict:
        return True
    return False


def rules() -> int:
    g = [Group(x) for x in ("A", "B", "C", "D", "E", "F", "G")]
    A, B, C, D, E, F, _ = g
    files = ["clients/A/x.agda", "clients/B/x.agda", "test/refused/A/y.agda", "test/refused/z.agda"]
    whole = [["test/refused/z.agda"], ["clients/A/x.agda", "test/refused/A/y.agda"], ["clients/B/x.agda"]]
    four = {A: 4.0, B: 1.0, C: 2.0, D: 2.0}
    log = [Heard(A, 0, 4), Heard(B, 0, 1), Heard(C, 2, 7), Heard(D, 5, 8)]
    both = [Heard(A, 0, 1), Heard(B, 0, 3), Heard(C, 4, 5)]
    peak: Mapping[Group, Peak] = {A: Known(5), B: Known(3), C: Unknown("cancelled"), D: Known(1)}
    runs = schedule([A, B, C, D], four, 2)
    none = Study({A: 1, B: 1}, {A: 1.0, B: 1.0}, {A: Unknown("-"), B: Unknown("-")}, 0.0)
    jobs = [Record("1", BASE, "studies1", "success", 9, 8, (Heard(Group("CA9A"), 0, 6),)), Record("2", BASE, "studies1", "cancelled", 2, 1, (Heard(Group("CA9A"), 0, 1),))]
    same = [(sorted(names), k) for k in range(1, 8) for names in (g, g[1:], [*g, Group("AA"), Group("a"), Group("Saved")])]

    def ids(n: int) -> dict[Group, int]:
        return {x: 1 for x in g[:n]}

    def agree(names: Sequence[Group], k: int) -> bool:
        return script_deals([f"clients/{x}/m.agda" for x in names], k)[0] == {f"clients/{x}/m.agda": f"studies{deal(names, k)[x] + 1}" for x in names}

    return report([
        ("the dealing: in turn, by bytes", deal([Group("a"), B, A, Group(BESIDE)], 2) == {A: 0, B: 1, Group("a"): 0}),
        ("the dealing: no job", refuses(lambda: deal(g, 0))),
        (f"the dealing and the script's agree on {len(same)} small studies", all(agree(names, k) for names, k in same)),
        ("the files: each once", coverage(files, whole) == []),
        ("the files: one left out", coverage(files, [whole[0], ["clients/A/x.agda"], whole[2]]) == ["left out: test/refused/A/y.agda"]),
        ("the files: one in two jobs", coverage(files, [*whole, ["clients/B/x.agda"]]) == ["twice: clients/B/x.agda"]),
        ("the files: one twice in the same job", coverage(files, [whole[0], whole[1], ["clients/B/x.agda"] * 2]) == ["twice: clients/B/x.agda"]),
        ("the files: a job is missing", coverage(files, whole[:2]) == ["left out: clients/B/x.agda"]),
        ("the files: an unknown one", coverage(files, [*whole, ["clients/C/x.agda"]]) == ["not of the study: clients/C/x.agda"]),
        ("moved: a directory at the end moves nothing", moved(ids(7), deal(g[:6], 3), deal(g, 3)) == 0),
        ("moved: one at the beginning moves all others", all(moved(ids(7), deal(g[1:], k), deal(g, k)) == 6 for k in (2, 3, 5))),
        ("the schedule: the next starts when one ends", runs == (Run(A, 0, 4), Run(B, 0, 1), Run(C, 1, 3), Run(D, 3, 5))),
        ("the log: a group ends when the next one starts, and the last ones at their last word or later",
         [ends(log, 9, Reading(True, f), 2) for f in (0, 0.5, 1)] == [(Run(A, 0, 5), Run(B, 0, 2), Run(C, 2, x), Run(D, 5, y)) for x, y in ((7, 8), (8, 8.5), (9, 9))]),
        ("the log: of two silent groups either can have ended", [ends(both, 6, Reading(s, 0), 2) for s in (True, False)]
         == [(Run(A, 0, 4), Run(B, 0, 3), Run(C, 4, 5)), (Run(A, 0, 1), Run(B, 0, 4), Run(C, 4, 5))]),
        ("the log: a later group that speaks first", [r.begin for r in ends([Heard(A, 0.2, 3), Heard(B, 0.1, 1), Heard(C, 2, 3)], 4, MIDDLE, 2)] == [0.1, 0.1, 2]),
        ("the log: a fifth group while four are at work", refuses(lambda: ends([Heard(A, 0, 3), Heard(B, 0, 3), Heard(C, 1, 3)], 4, MIDDLE, 2))),
        ("memory: one process, together, any order; the unknown one is counted", memory(runs, peak, 2) == Memory(5, 8, 8, 1)),
        ("memory: the order matters", memory(schedule([A, D, B], {A: 1, D: 3, B: 1}, 2), peak, 2) == Memory(5, 6, 8, 0)),
        ("memory: nothing known isn't nothing needed", outcome(none, 1).worst.unknown == 2),
        ("records: a cancelled job gives no time", samples(jobs, MIDDLE) == [(Group("CA9A"), 7)] and beside(jobs) == 1),
        ("a study can't get the same directory twice", refuses(lambda: none.with_group("A", 1, 1, Unknown("-")))),
        ("the outcome: five jobs for two groups", len(outcome(none, 5).seconds) == 5 and outcome(none, 5).work == 2),
        ("the outcome: never sooner than the longest group", all(outcome(Study(ids(6), {x: float(i + 1) for i, x in enumerate((A, B, C, D, E, F))}, {x: Unknown("-") for x in g[:6]}, 0.0), k).slowest >= 6 for k in (1, 3, 5))),
    ])


# --- The raw logs ------------------------------------------------------------------------------------------------------------

STAMP: Final = r"^\ufeff?(\S{26})\S*Z "


def clock(stamp: str) -> float:
    return datetime.fromisoformat(stamp.removesuffix("Z") + "+00:00").timestamp()


def read(logs: Path, listing: Path) -> int:
    """`listing`: run, job, name, result, start, end, attempt, as GitHub's list of the jobs has them."""
    tested = {second: merge for merge, _, second in (line.split() for line in git("log", "--first-parent", "--merges", "--format=%H %P", "-60", BASE).splitlines())}
    jobs, groups, checked = list[str](), list[str](), dict[Group, set[str]]()
    for row in sorted(line.rstrip("\n").split("\t") for line in listing.open(encoding="utf-8")):
        run, _, name, result, begun, ended, _ = row
        part = re.sub(r".*\((.*)\)", r"\1", name)
        seconds = clock(ended) - clock(begun)
        if result != "success":
            jobs.append(f"{run}\t\t{part}\t{result}\t0\t0")
            continue
        text = (logs / f"{run}-{part}.log").read_text(encoding="utf-8")
        merged = re.search(r"HEAD is now at \w+ Merge (\w{40}) into (\w{40})", text)
        need(merged is not None, f"{run}: no commit")
        assert merged is not None
        merge = tested[merged[1]]
        need(git("rev-parse", f"{merge}^1").strip() == merged[2], f"{run} tested another base than {merge} has")
        last_line = re.search(STAMP + rf"{part}: \d+ sources; groups (.*): \d+ files", text, re.M)
        need(last_line is not None, f"{run} {part}: no last line")
        assert last_line is not None
        first, last = dict[Group, float](), dict[Group, float]()
        for stamp, module, where in re.findall(STAMP + r" *Checking (\S+) \(\S*?/group-([^/]+)/", text, re.M):
            g, t = Group(where), clock(stamp) - clock(begun)
            first.setdefault(g, t)
            last[g] = t
            if merge == BASE:
                checked.setdefault(g, set()).add(module)
        start = min(first.values())
        order = [Group(g) for g in last_line[2].split()]
        jobs.append(f"{run}\t{merge}\t{part}\t{result}\t{seconds:.0f}\t{clock(last_line[1]) - clock(begun) - start:.1f}")
        groups += [f"{run}\t{part}\t{g}\t{first[g] - start:.1f}\t{last[g] - start:.1f}" for g in order]
    for name, head, lines in (("jobs", "run\ttested\tpart\tresult\tseconds\tfinish", jobs), ("groups", "run\tpart\tgroup\tfirst\tlast", groups),
                              ("checked", "group\tmodules", [f"{g}\t{' '.join(sorted(m))}" for g, m in sorted(checked.items())])):
        (RECORDED / f"{name}.tsv").write_text("\n".join([head, *lines]) + "\n", encoding="utf-8")
    print(f"{len(jobs)} jobs, {len(groups)} groups, {len(checked)} groups at the base")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="command", required=True)
    commands: Mapping[str, Callable[[], int]] = {"rules": rules, "landed": landed, "replay": replay, "compare": compare}
    for c in commands:
        sub.add_parser(c)
    r = sub.add_parser("read")
    r.add_argument("logs", type=Path)
    r.add_argument("jobs", type=Path)
    args = ap.parse_args()
    try:
        return read(args.logs, args.jobs) if args.command == "read" else commands[args.command]()
    except NoVerdict as e:
        print(f"no verdict: {e}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
