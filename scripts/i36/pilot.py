#!/usr/bin/env python3
"""Step I36: the pilot that REPORT-I35 proposes, replayed as it is worded. **It lands nothing.**

The scheduler is the one of scripts/i35/batch.py and the host the one of replay.py, both unchanged. New here:

    Gate      when a batch may be tried at all: "only when at least 4 changes are ready", in its three readings
    World     what goes wrong in one draw: failures, a pair that fails only together, one transient failure. It is drawn
              before any policy is looked at, so every policy meets the same one
    Price     what a run costs beyond the record
    Outcome   what became of every arrival, the ones that never landed included

Everything is a function of its arguments; the facts are read once. Used by study.py and test_i36.py.
"""
from __future__ import annotations

import enum
import functools
import json
import random
import sys
from collections.abc import Callable, Iterable
from dataclasses import dataclass, field, replace
from fractions import Fraction
from pathlib import Path
from typing import Final, Literal, assert_never

HERE: Final = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / "i35"), str(HERE.parent / "i27"), str(HERE.parent)]
import batch                                                      # noqa: E402
import change_routes                                              # noqa: E402
from batch import Candidate, Entry, Kind, Params                  # noqa: E402
from facts import Change, Minutes, RuleName                       # noqa: E402
from model import Host, Memory, judge                             # noqa: E402
from replay import Item, Recorded                                 # noqa: E402

ENOUGH: Final = 4                # "only when at least 4 changes are ready"


# ---------------------------------------------------------------------------------------------------------------
# The rules.

class Gate(enum.Enum):
    NONE = "no condition"
    READY = "four ready"                       # four changes could be chosen, whatever they are
    SHAREABLE = "four that may share"          # ... and none of the four has to be tested alone
    COMPATIBLE = "four that fit together"      # the batch would have four members


@dataclass(frozen=True)
class Policy:
    name: str
    size: int
    wait: float = 0.0
    gate: Gate = Gate.NONE
    rule: RuleName = "apart"
    stacks: bool = False
    streams: Literal["any", "same"] = "any"     # same: Lean changes with Lean changes, Agda changes with Agda changes
    batches: int | None = None                  # after so many batches the changes land one at a time


SERIAL: Final = Policy("one at a time", 1)
PILOT: Final = Policy("pilot: 4, no wait, four ready", 4, gate=Gate.READY)
SHAREABLE: Final = replace(PILOT, name="pilot, four that may share", gate=Gate.SHAREABLE)
COMPATIBLE: Final = replace(PILOT, name="pilot, four that fit together", gate=Gate.COMPATIBLE)
OPEN: Final = replace(PILOT, name="4, no wait, no condition", gate=Gate.NONE)
STREAMS: Final = replace(PILOT, name="pilot, never Lean with Agda", streams="same")
AUDIT: Final = Policy("I35's widest: 8, 5 min, shared lists, stacks, audit entries", 8, 300.0, rule="audit", stacks=True)


def choosable(s: batch.State, w: batch.World, now: float) -> list[Entry]:
    return [e for e in batch.offered(s, w).values() if e.ready <= now and e.needs <= s.landed]


def limits(p: Policy, s: batch.State, w: batch.World, now: float, joins: batch.Joins, done: int = 0) -> Params:
    """The size that holds for the next batch. Only `batch.form` reads the size, so a batch that was formed is resolved as
    batch.py says, however few are left behind it. `done`: the batches formed so far."""
    full, one = Params(p.size, p.wait), Params(1, 0.0)
    if p.batches is not None and done >= p.batches and s.active is None and not s.pending:
        return one
    if p.gate is Gate.NONE or s.active is not None or s.pending:
        return full
    here = choosable(s, w, now)
    match p.gate:
        case Gate.READY:
            return full if len(here) >= ENOUGH else one
        case Gate.SHAREABLE:
            return full if sum(e.alone is None for e in here) >= ENOUGH else one
        case Gate.COMPATIBLE:
            f = batch.form(batch.offered(s, w).values(), now, full, s.landed, s.passed, joins)
            return full if isinstance(f, batch.Form) and len(f.members) >= ENOUGH else one
    assert_never(p.gate)


@dataclass(frozen=True)
class Formed:
    at: float
    members: tuple[int, ...]
    choosable: int
    left: frozenset[int]                       # ready, looked at, and left out of this batch


class Known(tuple[batch.Line, ...]):
    """The lines of a journal that come with their fold."""
    state: batch.State


@dataclass
class Folded(Memory):
    """A journal that folds each line when it is written. batch.py folds the whole journal before every action, which is right
    for a restart and takes a hundred times as long as the rest of a replay."""
    state: batch.State = field(default_factory=batch.State)

    def write(self, line: batch.Line) -> None:
        super().write(line)
        self.state = batch.step(self.state, line)

    def read(self) -> Known:
        known = Known(self.lines)
        known.state = self.state
        return known


FOLD: Final = batch.fold


def fold(journal: Iterable[batch.Line]) -> batch.State:
    return journal.state if isinstance(journal, Known) else FOLD(journal)


setattr(batch, "fold", fold)         # `drive` compares the two at the end of every replay


def drive(host: Host, p: Policy, joins: batch.Joins, steps: int = 20_000) -> tuple[Memory, tuple[Formed, ...]]:
    """model.drive with a size that depends on the queue. It has no crashes: test_batch.py has those."""
    j, formed = Folded(), list[Formed]()
    for _ in range(steps):
        s = j.state
        w = host.observe(s.active)
        params = limits(p, s, w, host.now, joins, sum(len(f.members) > 1 for f in formed))
        action = batch.advance(host, j, host.now, params, joins)
        if isinstance(action, batch.Start):
            f = action.form
            assert len(f.members) <= params.size
            formed.append(Formed(host.now, tuple(e.pr for e in f.members), len(choosable(s, w, host.now)), frozenset(n for n, _ in f.left)))
        if not isinstance(action, batch.Wait):
            continue
        times = [t for t in (action.until, *host.runs.values(), *(e.ready for e in host.arrivals)) if t is not None and t > host.now]
        if s.halted is not None or not times:
            assert FOLD(j.lines) == j.state
            return j, tuple(formed)
        host.now = min(times)
    raise AssertionError("it doesn't come to an end")


# ---------------------------------------------------------------------------------------------------------------
# The recorded round.

@dataclass(frozen=True)
class Round:
    name: str
    changes: tuple[Change, ...]
    apart: dict[RuleName, dict[tuple[int, int], str]] = field(hash=False, compare=False)

    @functools.cached_property
    def of(self) -> dict[int, Change]:
        return {c.pr: c for c in self.changes}

    @functools.cached_property
    def floor(self) -> dict[str, float]:
        """replay.FLOOR: what a run costs when next to nothing is rebuilt."""
        return {s: min((c.run for c in self.changes if getattr(c, s) and c.run > 0), default=0.0) for s in ("lean", "agda")}

    def only(self, name: str, keep: Callable[[Change], bool]) -> Round:
        """The same round without the other changes. What stood on one of them then stands on `main`."""
        kept = [c for c in self.changes if keep(c)]
        prs = {c.pr for c in kept}
        return Round(name, tuple(replace(c, needs=tuple(n for n in c.needs if n in prs)) for c in kept), self.apart)


@functools.cache
def rounds() -> dict[str, Round]:
    data = json.loads((HERE / "facts.json").read_text())
    out: dict[str, Round] = {}
    for name, r in data.items():
        assert not r["unknown"], f"{name}: {r['unknown']} have too thin a record"
        changes = tuple(Change(**{**c, "needs": tuple(c["needs"]), **{k: Minutes(**c[k]) for k in ("tested", "own", "push")}}) for c in r["changes"])
        out[name] = Round(name, changes, {k: {(a, b): w for a, b, w in v} for k, v in r["apart"].items()})
    day = out["day"]
    lean = out["lean"] = day.only("lean", lambda c: c.lean and not c.agda)
    out["backlog"] = replace(lean, name="backlog", changes=tuple(replace(c, ready=0.001 * k, word=0.0, lag=0.0) for k, c in enumerate(lean.changes)))
    return out


# ---------------------------------------------------------------------------------------------------------------
# What goes wrong.

class Failures(enum.Enum):
    INDEPENDENT = "each by itself"
    TOGETHER = "three neighbours at a time"
    PAIR = "each by itself, and one pair that fails only together"


@dataclass(frozen=True)
class World:
    red: frozenset[int] = frozenset()                    # fail on any newer `main`: back to the owner, for good
    clash: frozenset[frozenset[int]] = frozenset()       # pass alone, fail together
    flaky: int | None = None                             # the first run with this change ends in a transient failure


NEIGHBOURS: Final = 3


def draw(r: Round, p: float, kind: Failures, seed: int, transient: bool = True) -> World:
    """The same seed gives the same world to every policy, and a higher chance only adds failures to it."""
    assert 0 <= p <= 1
    rng = random.Random(seed)
    order = [c.pr for c in sorted(r.changes, key=lambda c: (c.ready, c.pr))]
    luck = [rng.random() for _ in order]
    shift = rng.randrange(NEIGHBOURS)
    if kind is Failures.TOGETHER:
        luck = [luck[(k + shift) // NEIGHBOURS] for k in range(len(order))]
    pairs = meeting(r)
    pair = pairs[rng.randrange(len(pairs))] if pairs else None
    flaky = rng.choice(order)
    return World(frozenset(n for n, u in zip(order, luck) if u < p), frozenset({pair}) if kind is Failures.PAIR and pair else frozenset(),
                 flaky if transient else None)


@functools.cache
def meeting(r: Round) -> tuple[frozenset[int], ...]:
    """The pairs that waited at the same time in the record and that the pilot would let share a batch."""
    free = [c for c in r.changes if c.alone["apart"] is None]
    return tuple(frozenset((a.pr, b.pr)) for a in free for b in free
                 if a.pr < b.pr and max(a.word, b.word) < min(a.landed, b.landed) and b.pr not in a.needs and a.pr not in b.needs
                 and (a.pr, b.pr) not in r.apart["apart"] and (b.pr, a.pr) not in r.apart["apart"])


# ---------------------------------------------------------------------------------------------------------------
# What a run costs.

@dataclass(frozen=True)
class Price:
    """`share` and `each` are those of replay.Cost. The others are seconds, 0 in I35."""
    name: str = "as I35 assumed"
    share: float = 1.0
    each: float = 60.0
    mixed: float = 0.0           # more, when a batch brings Lean and Agda together and no member of it did by itself
    lost: float = 0.0            # more, when a run with Lean in it can't have been built ahead: a batch, or what follows one
    around: float | None = None  # what the queue spends around any run; None: what the record says
    saved: float = 0.0           # less, for every run with Lean in it (step I37's finding)

    def seconds(self, r: Round, members: tuple[Change, ...], ahead: bool) -> tuple[float, float]:
        """`ahead`: the run before was a single one, so the next change could have been built meanwhile."""
        several = len(members) > 1
        lean, agda = any(c.lean for c in members), any(c.agda for c in members)
        run = 0.0
        for suite in ("lean", "agda"):
            of = [c.full if several else c.run for c in members if getattr(c, suite)]
            if of:
                floor = r.floor[suite]
                over = sum(max(0.0, x - floor) for x in of) - max(0.0, max(of) - floor)
                run = max(run, max(of) + self.share * over)
        if several and lean and agda and not any(c.lean and c.agda for c in members):
            run += self.mixed
        if lean and run:
            run += self.lost * (several or not ahead) - self.saved
        around = max(c.around for c in members) if self.around is None else self.around
        assert run >= 0
        return run, around + self.each * (len(members) - 1)


def runner(parts: Iterable[Minutes]) -> float:
    """Several changes in one run: each job runs once, and takes as long as its longest."""
    xs = list(parts)
    return max(m.lean for m in xs) + max(m.agda for m in xs) + max(m.common for m in xs)


# ---------------------------------------------------------------------------------------------------------------
# The replay.

class Keyed(Candidate):
    """A candidate that works its key out once; batch.py does at every use."""
    @functools.cached_property
    def key(self) -> str:
        return super().key


@dataclass
class Stage(Recorded):
    """replay.Recorded that also knows what a run costs and which one ends in a transient failure."""
    round_: Round = field(default_factory=lambda: Round("", (), {}))
    price: Price = field(default_factory=Price)
    flaky: int | None = None
    spent: list[tuple[tuple[int, ...], float]] = field(default_factory=list)      # every attempt, with its seconds
    alone: dict[str, float] = field(default_factory=dict)                         # ... and its run's, by the run's name

    def build(self, base: str, members: tuple[Entry, ...], policy: str) -> Candidate | batch.Conflict:
        c = super().build(base, members, policy)
        return c if isinstance(c, batch.Conflict) else Keyed(c.base, c.members, c.commit, c.tree, c.checks, c.policy)

    def test(self, candidate: Candidate, attempt: int) -> None:
        if (candidate.key, attempt) not in self.runs:
            ahead = not self.tests or len(self.tests[-1]) == 1
            run, around = self.price.seconds(self.round_, tuple(self.round_.of[n] for n in candidate.prs), ahead)
            seconds = run + around
            self.alone[f"{candidate.key}/{attempt}"] = run
            self.runs[candidate.key, attempt] = self.now + seconds
            self.tests.append(candidate.prs)
            self.spent.append((candidate.prs, seconds))

    def transient(self, c: Candidate, attempt: int) -> Kind | None:
        first = next((t for t in self.tests if self.flaky in t), None)
        return "transient" if attempt == 1 and first == c.prs else None


@dataclass(frozen=True)
class Outcome:
    """Seconds from the round's origin. Every arrival is in exactly one of `landed`, `returned` and `stranded`."""
    landed: dict[int, float]
    returned: dict[int, float]           # to its owner, with the run that failed
    stranded: frozenset[int]             # never tested: what it was built on was returned
    formed: tuple[Formed, ...]
    tests: tuple[tuple[int, ...], ...]   # every attempt
    landings: tuple[tuple[int, ...], ...]
    end: float
    busy: float
    queue_minutes: float                 # runner minutes: of the queue's own runs
    main_minutes: float                  # ... of main's run after every landing
    own_minutes: float                   # ... of every arrival's run on its own head
    lines: tuple[batch.Line, ...]        # the scheduler's journal
    alone: dict[str, float]              # for each attempt "key/attempt", the seconds of its run without what is around it


def replay(r: Round, p: Policy, world: World = World(), price: Price = Price()) -> Outcome:
    items = {c.pr: Item(c.pr, "", change_routes.Suites(c.lean, c.agda), f"h{c.pr}", "", frozenset(), c.ready, c.word, frozenset(c.needs), c.lag,
                        c.landed, c.around, c.run, 0.0, 0.0, 0.0) for c in r.changes}
    table = r.apart[p.rule]

    def joins(members: tuple[Entry, ...], e: Entry) -> str | None:
        mine = r.of[e.pr]
        if p.streams == "same" and any((r.of[m.pr].lean, r.of[m.pr].agda) != (mine.lean, mine.agda) for m in members):
            return "not of the same stream"
        return next((w for m in members if (w := table.get((m.pr, e.pr))) is not None), None)
    arrivals = tuple(Entry(c.pr, f"h{c.pr}", "clean", c.ready, frozenset(c.needs), c.alone[p.rule]) for c in r.changes)
    host = Stage(lambda t: bool(t & world.red) or any(c <= t for c in world.clash), arrivals, items=items, stacks=p.stacks,
                 round_=r, price=price, flaky=world.flaky)
    host.kinds = host.transient
    host.runs.update({(f"alarm {k}", 0): t for k, t in enumerate(sorted({c.word for c in r.changes}))})
    host.lags = tuple(sorted({c.lag for c in r.changes if c.needs and c.lag}))
    journal, formed = drive(host, p, joins)
    judge(host, journal)
    assert batch.fold(journal.lines).halted is None
    built = {x.candidate.key: x.candidate.prs for x in journal.lines if isinstance(x, batch.Built)}
    landings = [(built[x.key], x.at) for x in journal.lines if isinstance(x, batch.Landed)]
    landed = {n: at for prs, at in landings for n in prs}
    returned = {x.pr: x.at for x in journal.lines if isinstance(x, batch.Returned) and x.head}
    everyone = {c.pr for c in r.changes}
    stranded = frozenset(everyone - landed.keys() - returned.keys())
    assert not landed.keys() & returned.keys() and landed.keys() | returned.keys() <= everyone
    assert not landed.keys() & world.red, "a change that fails is on main"
    assert all(set(r.of[n].needs) & (returned.keys() | stranded) for n in stranded), "left behind without a reason"
    out = Outcome(landed, returned, stranded, formed, tuple(t for t, _ in host.spent), tuple(prs for prs, _ in landings),
                  max([*landed.values(), *returned.values()]), sum(s for _, s in host.spent),
                  sum(runner(r.of[n].tested for n in t) for t, _ in host.spent),
                  sum(runner(r.of[n].push for n in t) for t, _ in landings),
                  sum(runner([c.own]) for c in r.changes), tuple(journal.lines), host.alone)
    assert sum(map(len, out.landings)) == len(landed)
    return out


# ---------------------------------------------------------------------------------------------------------------
# The case that a formula covers: one full batch, everybody fits, everybody fails independently.

def balanced(n: int, red: frozenset[int]) -> int:
    """How many runs the scheduler needs for n changes that are ready at once, when exactly `red` fail."""
    from model import entry, fails_alone, never
    host = Host(fails_alone(red), tuple(entry(k) for k in range(1, n + 1)))
    journal, _ = drive(host, Policy("", n, gate=Gate.READY if n >= ENOUGH else Gate.NONE), never)
    judge(host, journal)
    assert batch.fold(journal.lines).landed == frozenset(range(1, n + 1)) - red
    return len(host.tests)


def groups(n: int) -> list[int]:
    """The groups of the halving that can be split."""
    return [] if n == 1 else [n, *groups(n // 2), *groups(n - n // 2)]


def formula(n: int, p: Fraction) -> Fraction:
    """The review of 24 December: the first run, and two for every group of the halving in which something fails."""
    return 1 + sum((2 * (1 - (1 - p) ** k) for k in groups(n)), Fraction(0))
