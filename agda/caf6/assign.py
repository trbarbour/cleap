"""How the Agda check finds its groups and deals them to its jobs, as a model (step CAF6; doc/reports/REPORT-CAF6.md).

Pure functions on paths, texts and seconds. The script that this models is agda/scripts/check.sh, and replay.py compares the
two. A *root* is one file that the parts modules, studies1 and studies2 check for itself: a client, which Agda must accept, or
a file under test/refused, which it must refuse. A *group* is a directory of roots; `.` holds the files beside those
directories. A group is checked in a copy of its own, which starts from the checked sources.
"""
from __future__ import annotations

import hashlib
import heapq
import re
from collections.abc import Callable, Iterable, Mapping, Sequence
from dataclasses import dataclass
from typing import Final, Literal, get_args

Part = Literal["modules", "studies1", "studies2"]
PARTS: Final[tuple[Part, ...]] = get_args(Part)
STUDIES: Final[tuple[Part, Part]] = ("studies1", "studies2")
Kind = Literal["accepted", "refused"]
Dealing = Mapping[str, Part]
Rule = Callable[[Iterable[str]], Dealing]
BESIDE: Final = "."
TOPS: Final[tuple[tuple[str, Kind], ...]] = (("clients/", "accepted"), ("test/refused/", "refused"))
SOURCE: Final = re.compile(r"\.agda$|\.lagda$|\.lagda\.[^/]*$")
IMPORT: Final = re.compile(r"^\s*(?:open\s+)?import\s+(\S+)", re.M)
COMMENT: Final = re.compile(r"\{-.*?-\}", re.S)


@dataclass(frozen=True, order=True)
class Root:
    path: str           # below agda/
    group: str
    kind: Kind


def root_of(path: str) -> Root | None:
    """The root that a path is, if the check takes it for one. The drivers in clients/main belong to another part."""
    if not SOURCE.search(path):
        return None
    for top, kind in TOPS:
        if path.startswith(top) and not path.startswith("clients/main/"):
            below = path.removeprefix(top)
            return Root(path, below.split("/")[0] if "/" in below else BESIDE, kind)
    return None


def discover(paths: Iterable[str]) -> tuple[Root, ...]:
    return tuple(sorted(r for r in map(root_of, paths) if r is not None))


def in_order(groups: Iterable[str]) -> list[str]:
    """`LC_ALL=C sort -u`."""
    return sorted(set(groups), key=str.encode)


def alternate(groups: Iterable[str]) -> Dealing:
    """The present rule: in the order of their names, the directories go to the two jobs in turn."""
    directories = [g for g in in_order(groups) if g != BESIDE]
    dealing: dict[str, Part] = {BESIDE: "modules"}
    return dealing | {g: STUDIES[i % 2] for i, g in enumerate(directories)}


def by_name(groups: Iterable[str]) -> Dealing:
    """The stable rule: a directory's own name decides, by the parity of the first 32 bits of its SHA-256."""
    def part(g: str) -> Part:
        return "modules" if g == BESIDE else STUDIES[int(hashlib.sha256(g.encode()).hexdigest()[:8], 16) % 2]
    return {g: part(g) for g in in_order({BESIDE, *groups})}


RULES: Final[Mapping[str, Rule]] = {"alternate": alternate, "by-name": by_name}


def moved(before: Dealing, after: Dealing) -> list[str]:
    return [g for g in in_order(before) if g in after and before[g] != after[g]]


def uncovered(roots: Iterable[Root], done: Mapping[Part, Sequence[str]]) -> list[str]:
    """Findings, given the files that each job says it checked: every root exactly once over all jobs, and nothing else."""
    count: dict[str, list[Part]] = {r.path: [] for r in roots}
    findings = []
    for part, files in done.items():
        for f in files:
            if f in count:
                count[f].append(part)
            else:
                findings.append(f"{f} is checked by {part} and is no root")
    findings += [f"{f} is checked by no job" if not ps else f"{f} is checked {len(ps)} times: {' '.join(ps)}" for f, ps in sorted(count.items()) if len(ps) != 1]
    return findings


# What a group checks besides its own files.

def module_name(path: str) -> str:
    below = re.sub(r"^(src|clients|test/refused)/", "", path)
    return SOURCE.sub("", below).replace("/", ".")


def imports_of(text: str) -> frozenset[str]:
    """The modules that a text imports. Good enough for this study, whose comments start their lines with `--`; replay.py
    compares the outcome with what Agda says that it checks."""
    return frozenset(IMPORT.findall(COMMENT.sub("", text)))


def reached(imports: Mapping[str, frozenset[str]], start: Iterable[str]) -> frozenset[str]:
    """The modules of the clients that `start` needs, those in `start` included. Sources are checked before any group."""
    seen: set[str] = set()
    waiting = [m for m in start if m in imports]
    while waiting:
        m = waiting.pop()
        if m not in seen:
            seen.add(m)
            waiting += [i for i in imports[m] if i in imports]
    return frozenset(seen)


def again(roots: Sequence[Root], texts: Mapping[str, str]) -> dict[str, frozenset[str]]:
    """For each group, the clients of other groups that it checks once more, because it imports them."""
    clients = {module_name(r.path): imports_of(texts[r.path]) for r in roots if r.kind == "accepted"}
    home = {module_name(r.path): r.group for r in roots if r.kind == "accepted"}
    starts: dict[str, set[str]] = {}
    for r in roots:
        starts.setdefault(r.group, set()).update({module_name(r.path)} if r.kind == "accepted" else imports_of(texts[r.path]))
    return {g: frozenset(m for m in reached(clients, s) if home[m] != g) for g, s in starts.items()}


# Load and time.

def finish(seconds: Iterable[float], workers: int) -> float:
    """When the last of these is ready, if each worker takes the next one in this order (`xargs -P`)."""
    free = [0.0] * workers
    end = 0.0
    for s in seconds:
        at = heapq.heappop(free) + s
        heapq.heappush(free, at)
        end = max(end, at)
    return end


@dataclass(frozen=True)
class Loads:
    seconds: tuple[float, float]    # the work of the two jobs
    ends: tuple[float, float]       # when their groups are ready

    @property
    def longer(self) -> float:
        return max(self.ends)

    @property
    def excess(self) -> float:
        """How much more than half of the work the fuller job has, as a part of half of the work."""
        half = sum(self.seconds) / 2
        return max(self.seconds) / half - 1 if half else 0.0


def loads(dealing: Dealing, order: Sequence[str], cost: Mapping[str, float], workers: int) -> Loads:
    """`order` is the one in which the script starts groups."""
    a, b = ([cost[g] for g in order if dealing[g] == p] for p in STUDIES)
    return Loads((sum(a), sum(b)), (finish(a, workers), finish(b, workers)))
