#!/usr/bin/env python3
"""Step I35: a host in memory for the model of batch.py, with a clock of its own, crashes on demand and a judge.

A tree is the set of changes in it, and `faulty` says of any tree whether the checks fail on it: so a change that fails
alone, two that fail only together, and one that hides another's fault are all one function. Used by test_batch.py and
perf.py. Nothing here reads a file, a clock or a network.

    scripts/i35/model.py      prints a sample journal: eight changes, of which the sixth fails
"""
from __future__ import annotations

import hashlib
import json
from collections.abc import Callable, Iterable, Sequence
from dataclasses import asdict, dataclass, field, replace

import batch
from batch import Active, Candidate, Conflict, Entry, Kind, Line, Member, Merged, Params, Refused, Verdict, World

CHECKS = ("changes", "scripts", "build", "all green")


class Crash(Exception):
    """The process ends here. What was done stays done."""


@dataclass
class Memory:
    """The journal, on a disk that survives a crash."""
    lines: list[Line] = field(default_factory=list)
    tick: Callable[[], None] = lambda: None

    def read(self) -> Sequence[Line]:
        return tuple(self.lines)

    def write(self, line: Line) -> None:
        self.tick()
        self.lines.append(line)
        self.tick()


Faulty = Callable[[frozenset[int]], bool]


def fails_alone(bad: Iterable[int]) -> Faulty:
    b = frozenset(bad)
    return lambda tree: bool(tree & b)


@dataclass
class Move:
    """One move of `main`, as the host saw it."""
    before: str
    after: str
    candidate: str | None                # the key; None: somebody else's
    at: float


@dataclass
class Host:
    faulty: Faulty
    arrivals: tuple[Entry, ...] = ()
    minutes: Callable[[Candidate], float] = lambda c: 10.0
    kinds: Callable[[Candidate, int], Kind | None] = lambda c, attempt: None    # another end of an attempt than its checks'
    conflicts: Callable[[frozenset[int], Entry], str | None] = lambda tree, e: None
    before_merge: Callable[["Host"], None] | None = None      # what others do between the last look and the merge
    pinned: bool = True                  # does the host refuse a merge when `main` isn't the expected base?
    now: float = 0.0
    main: str = "m0"
    red: str | None = None
    policy: str = "p1"
    gone: set[int] = field(default_factory=set)
    changed: dict[int, Entry] = field(default_factory=dict)
    slow: frozenset[int] = frozenset()   # landed, and never shown as merged
    trees: dict[str, frozenset[int]] = field(default_factory=lambda: {"m0": frozenset()})
    runs: dict[tuple[str, int], float] = field(default_factory=dict)     # (commit, attempt): when it ends
    moves: list[Move] = field(default_factory=list)
    tests: list[tuple[int, ...]] = field(default_factory=list)
    crash_at: int | None = None
    ticks: int = 0

    def tick(self) -> None:
        self.ticks += 1
        if self.crash_at == self.ticks:
            raise Crash

    def entries(self) -> dict[int, Entry]:
        return {e.pr: self.changed.get(e.pr, e) for e in self.arrivals if e.ready <= self.now and e.pr not in self.gone}

    def observe(self, active: Active | None) -> World:
        verdict = None
        landed_as = None
        if active is not None:
            c = active.candidate
            end = self.runs.get((c.commit, active.attempt))
            if end is not None:
                verdict = self.verdict(c, active.attempt) if end <= self.now else Verdict("running")
            landed_as = next((m.after for m in self.moves if m.candidate == c.key), None)
        landed = frozenset().union(*(self.trees[m.after] for m in self.moves if m.candidate is not None))
        return World(self.main, self.red, self.entries(), self.policy, verdict, landed_as, landed & self.slow)

    def verdict(self, c: Candidate, attempt: int) -> Verdict:
        run = f"{c.key}/{attempt}"
        kind = self.kinds(c, attempt)
        if kind is None:
            kind = "product" if self.faulty(self.trees[c.commit]) else "green"
        return Verdict(kind, run, c.commit, frozenset(CHECKS) if kind == "green" else frozenset(), f"{kind} in {c.prs}")

    def build(self, base: str, members: tuple[Entry, ...], policy: str) -> Candidate | Conflict:
        tree = self.trees[base]
        for e in members:
            if (why := self.conflicts(tree, e)) is not None:
                return Conflict(e.pr, why)
            tree |= {e.pr}
        commit = hashlib.sha256(repr((base, [(e.pr, e.head) for e in members])).encode()).hexdigest()[:12]
        self.trees[commit] = tree
        return Candidate(base, tuple(Member(e.pr, e.head, e.review) for e in members), commit, f"tree of {sorted(tree)}", CHECKS, policy)

    def test(self, candidate: Candidate, attempt: int) -> None:
        self.tick()
        if (candidate.commit, attempt) not in self.runs:       # asked twice, run once
            self.runs[candidate.commit, attempt] = self.now + 60 * self.minutes(candidate)
            self.tests.append(candidate.prs)
        self.tick()

    def merge(self, candidate: Candidate, expected_base: str) -> Merged | Refused:
        self.tick()
        if self.before_merge is not None:
            act, self.before_merge = self.before_merge, None
            act(self)
        if self.pinned and self.main != expected_base:
            return Refused("main isn't the expected base")
        after = candidate.commit if self.main == expected_base else f"{candidate.commit}+{self.main}"
        self.trees[after] = self.trees[self.main] | set(candidate.prs)
        self.moves.append(Move(self.main, after, candidate.key, self.now))
        self.main = after
        self.tick()                                             # a crash here is also an answer that got lost
        return Merged(after)

    def push(self, name: str) -> None:
        """Somebody else lands something."""
        self.trees[name] = self.trees[self.main]
        self.moves.append(Move(self.main, name, None, self.now))
        self.main = name


def never(members: tuple[Entry, ...], e: Entry) -> str | None:
    return None


def drive(host: Host, params: Params, joins: batch.Joins = never, journal: Memory | None = None, steps: int = 10_000) -> Memory:
    """Runs until nothing is left to do, or a person is needed. A crash is followed by a new start on the same journal."""
    j = journal if journal is not None else Memory()
    j.tick = host.tick
    for _ in range(steps):
        try:
            action = batch.advance(host, j, host.now, params, joins)
        except Crash:
            continue
        if not isinstance(action, batch.Wait):
            continue
        times = [t for t in (action.until, *host.runs.values(), *(e.ready for e in host.arrivals)) if t is not None and t > host.now]
        if batch.fold(j.lines).halted is not None or not times:
            return j
        host.now = min(times)
    raise AssertionError("it doesn't come to an end")


def judge(host: Host, j: Memory, foreign: bool = False) -> None:
    """What must hold of every history, whatever happened in it. `foreign`: others may have landed too."""
    s = batch.fold(j.lines)
    built = {x.candidate.key: x.candidate for x in j.lines if isinstance(x, batch.Built)}
    begun = {x.key for x in j.lines if isinstance(x, batch.Landing)}
    ours = [m for m in host.moves if m.candidate is not None]
    assert foreign or len(ours) == len(host.moves)
    told = [x.key for x in j.lines if isinstance(x, batch.Landed)]
    assert told == [m.candidate for m in ours][:len(told)] and len(ours) - len(told) <= 1, "the journal is behind by one move at most"
    seen: list[int] = []
    for m in ours:
        assert m.candidate is not None and m.candidate in begun, "announced before it was asked for"
        c = built[m.candidate]
        if host.pinned:
            assert m.before == c.base and m.after == c.commit, "a move from the tested base to the tested commit"
            assert not host.faulty(host.trees[c.commit]), "a tree whose checks fail is on main"
        runs = [k for (commit, k), end in host.runs.items() if commit == c.commit and end <= m.at]
        assert any(host.verdict(c, k).kind == "green" for k in runs), "a green run of this very commit, before the move"
        seen += c.prs
    assert len(seen) == len(set(seen)), "a change is on main once"
    assert s.landed <= set(seen)
    if s.halted is None:
        for n, e in host.entries().items():
            open_need = e.needs - s.landed
            assert n in s.landed or (n, e.head) in s.returned or open_need, f"#{n} was lost"


def entry(pr: int, ready: float = 0.0, needs: Iterable[int] = (), alone: str | None = None) -> Entry:
    return Entry(pr, f"h{pr}", f"r{pr}", ready, frozenset(needs), alone)


def renewed(e: Entry, at: float) -> Entry:
    return replace(e, head=e.head + "'", review=e.review + "'", ready=at)


def sample() -> None:
    host = Host(fails_alone([6]), tuple(entry(n) for n in range(1, 9)))
    journal = drive(host, Params())
    judge(host, journal)
    for line in journal.lines:
        what: dict[str, object] = {"event": type(line).__name__, **asdict(line)}
        print(json.dumps(what, default=list))


if __name__ == "__main__":
    sample()
