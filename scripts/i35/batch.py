#!/usr/bin/env python3
"""Step I35: a model of bounded batches with recursive subdivision (doc/TASK-I35.md section 2). **It lands nothing.**

Nothing here talks to GitHub. `Hub` is what the model asks of a host; its implementations are in test_batch.py (in memory), in
perf.py and replay.py (a clock and recorded times) and, since the live pilot, in scripts/batch_pilot.py (GitHub).

    form       which changes make the next batch, or how long to wait for more (pure)
    fold       the state, from the journal alone (pure): a restart has nothing else to restore
    decide     the next action, from the state, one observation and the clock (pure)
    advance    one action with its effects; an effect is announced in the journal before it is asked for

The three rules that everything rests on, asserted where they apply:
    1. A batch lands only on the base it was tested on, by one move of `main`, with every exact head it was tested with.
    2. After a failure the older half is resolved first, and the younger half is built again on what then is `main`.
    3. The deadline is a function of the oldest entry's own readiness, so no arrival, restart or split can move it.
"""
from __future__ import annotations

import hashlib
import json
from collections.abc import Callable, Iterable, Mapping, Sequence
from dataclasses import dataclass, replace
from typing import Final, Literal, Protocol, assert_never


# ---------------------------------------------------------------------------------------------------------------
# Parameters and entries.

@dataclass(frozen=True)
class Params:
    size: int = 8
    wait: float = 300.0        # seconds from the oldest entry's readiness; 0: never wait for company
    retries: int = 1           # of one candidate, and only after a transient failure that was diagnosed

    def __post_init__(self) -> None:
        if not 1 <= self.size <= 32:
            raise ValueError(f"size {self.size}: not between 1 and 32")
        if not 0 <= self.wait <= 3600:
            raise ValueError(f"wait {self.wait}: not between 0 and 3600 seconds")
        if not 0 <= self.retries <= 3:
            raise ValueError(f"retries {self.retries}: not between 0 and 3")


@dataclass(frozen=True)
class Entry:
    """One pull request as the queue sees it now. It is ready: reviewed, authorised, its own checks green."""
    pr: int
    head: str
    review: str                          # the receipt that names this head
    ready: float                         # since when; kept through restarts, withdrawals of others and splits
    needs: frozenset[int] = frozenset()  # changes that must land before it, or stand before it in its batch
    alone: str | None = None             # why it may only be tested alone


@dataclass(frozen=True)
class Member:
    pr: int
    head: str
    review: str


RECONCILE: Final = 300.0     # how long the host may take to show a landed pull request as merged

Joins = Callable[[tuple[Entry, ...], Entry], str | None]     # why an entry can't join these members, or None


def age(e: Entry) -> tuple[float, int]:
    return e.ready, e.pr


@dataclass(frozen=True)
class Form:
    members: tuple[Entry, ...]
    left: tuple[tuple[int, str], ...]    # who was looked at and left out, and why
    passed: frozenset[int]               # of these, the ones that a younger member goes ahead of


@dataclass(frozen=True)
class Fill:
    until: float                         # the deadline


def form(entries: Iterable[Entry], now: float, params: Params, landed: frozenset[int], passed: frozenset[int],
         joins: Joins) -> Form | Fill | None:
    """The oldest entry that can go, and as many after it as fit; None when there is none. An entry in `passed` was gone
    ahead of once, and isn't again. `Fill`: there is room, and the oldest entry's deadline lies ahead."""
    waiting = sorted((e for e in entries if e.ready <= now), key=age)
    members: list[Entry] = []
    left: list[tuple[int, str]] = []
    skipped: list[Entry] = []
    over: set[int] = set()
    while len(members) < params.size:
        # The oldest that can go. A dependant is looked at again once what it needs is in: it may be the older one.
        have = landed | {m.pr for m in members}
        e = next((e for e in waiting if e.needs <= have), None)
        if e is None:
            break
        waiting.remove(e)
        if not members:
            members.append(e)
            if e.alone is not None or params.size == 1:
                return Form((e,), (), frozenset())
            continue
        ahead_of = frozenset(x.pr for x in skipped if age(x) < age(e))
        why = (f"tested alone: {e.alone}" if e.alone is not None else
               f"#{min(ahead_of & passed)} would be passed a second time" if ahead_of & passed else joins(tuple(members), e))
        if why is not None:
            left.append((e.pr, why))
            skipped.append(e)
            continue
        members.append(e)
        over |= ahead_of
    left += [(e.pr, f"needs #{min(e.needs - landed)}") for e in waiting if e.needs - landed - {m.pr for m in members}]
    if not members:
        return None
    deadline = members[0].ready + params.wait
    if len(members) < params.size and now < deadline:
        return Fill(deadline)
    return Form(tuple(members), tuple(left), frozenset(over))


def split(group: tuple[int, ...]) -> tuple[tuple[int, ...], tuple[int, ...]]:
    assert len(group) >= 2, "a group of one isn't split"
    k = len(group) // 2
    return group[:k], group[k:]


# ---------------------------------------------------------------------------------------------------------------
# The candidate and its evidence.

@dataclass(frozen=True)
class Candidate:
    base: str
    members: tuple[Member, ...]          # in the order in which they were merged
    commit: str
    tree: str
    checks: tuple[str, ...]              # the names that must pass, read from the candidate's own tree
    policy: str                          # the version of the rules and of the workflow

    @property
    def key(self) -> str:
        """The same base, heads and policy make the same candidate; the attempt isn't part of it."""
        text = json.dumps([self.base, [(m.pr, m.head, m.review) for m in self.members], self.policy])
        return hashlib.sha256(text.encode()).hexdigest()[:16]

    @property
    def prs(self) -> tuple[int, ...]:
        return tuple(m.pr for m in self.members)


Kind = Literal["running", "green", "product", "transient", "cancelled", "missing", "unknown"]


@dataclass(frozen=True)
class Verdict:
    """What the run of one attempt says. `product`: a check failed on what it checks. `transient`: a failure outside the
    change whose cause is known (a download refused, a machine lost). Everything else that isn't green stops the queue."""
    kind: Kind
    run: str = ""                        # the run's id; it must be a run of this very commit
    commit: str = ""
    passed: frozenset[str] = frozenset()
    why: str = ""


@dataclass(frozen=True)
class World:
    """One observation, read afresh before every decision."""
    main: str
    red: str | None                      # why `main` is red
    entries: Mapping[int, Entry]         # what is open, ready, reviewed and allowed at this moment
    policy: str
    verdict: Verdict | None = None       # of the active candidate's newest attempt; None: it has no run
    landed_as: str | None = None         # the move of `main` that brought the active candidate, if it is there
    still_open: frozenset[int] = frozenset()   # landed changes whose pull request the host doesn't show as merged yet


# ---------------------------------------------------------------------------------------------------------------
# The journal. A line is written before an effect is asked for, and another when its result is known.

@dataclass(frozen=True)
class Formed:
    at: float
    group: tuple[int, ...]
    passed: tuple[int, ...]


@dataclass(frozen=True)
class Built:
    at: float
    candidate: Candidate


@dataclass(frozen=True)
class Testing:                           # announced before the run is asked for
    at: float
    key: str
    attempt: int


@dataclass(frozen=True)
class Landing:                           # announced before the merge is asked for
    at: float
    key: str
    run: str


@dataclass(frozen=True)
class Landed:
    at: float
    key: str
    merge: str


@dataclass(frozen=True)
class NotMerged:                         # the host answered, and refused
    at: float
    key: str
    why: str


@dataclass(frozen=True)
class Split:
    at: float
    key: str
    run: str
    why: str


@dataclass(frozen=True)
class Returned:
    """A change goes back to its owner, with what it was tested on. That it is at fault isn't claimed: on this base it
    fails, and what landed before it may be the other half of the reason."""
    at: float
    pr: int
    head: str
    base: str
    run: str
    why: str


@dataclass(frozen=True)
class Stale:                             # the candidate is given up; its members that are still valid are built again
    at: float
    key: str
    why: str


@dataclass(frozen=True)
class Halted:
    at: float
    why: str


@dataclass(frozen=True)
class Resumed:                           # a person's word
    at: float


Line = Formed | Built | Testing | Landing | NotMerged | Landed | Split | Returned | Stale | Halted | Resumed


@dataclass(frozen=True)
class Active:
    candidate: Candidate
    attempt: int = 0                     # 0: no run was asked for yet
    landing: bool = False                # the merge was asked for, and its answer isn't known
    refused: str | None = None           # the merge was asked for, and refused


@dataclass(frozen=True)
class State:
    pending: tuple[tuple[int, ...], ...] = ()          # groups to be resolved, the older first; the first may be active
    active: Active | None = None
    landed: frozenset[int] = frozenset()
    returned: frozenset[tuple[int, str]] = frozenset()  # (change, head): the same head doesn't come back by itself
    passed: frozenset[int] = frozenset()
    halted: str | None = None
    settled: float = 0.0                 # when the last batch landed


def step(s: State, line: Line) -> State:
    match line:
        case Formed(_, group, passed):
            assert not s.pending and s.active is None and group, "a new batch only when the last one is resolved"
            return replace(s, pending=(group,), passed=s.passed | set(passed))
        case Built(_, c):
            assert s.active is None and s.pending and set(c.prs) <= set(s.pending[0]), "a candidate of the first group"
            return replace(s, active=Active(c), pending=(c.prs, *s.pending[1:]))
        case Testing(_, key, attempt):
            a = _active(s, key)
            assert attempt == a.attempt + 1 and not a.landing
            return replace(s, active=replace(a, attempt=attempt))
        case Landing(_, key, _):
            return replace(s, active=replace(_active(s, key), landing=True))
        case NotMerged(_, key, why):
            return replace(s, active=replace(_active(s, key), landing=False, refused=why))
        case Landed(at, key, _):
            c = _active(s, key).candidate
            assert not s.landed & set(c.prs), "a change lands once"
            return replace(s, active=None, pending=s.pending[1:], landed=s.landed | set(c.prs),
                           passed=s.passed - set(c.prs), settled=at)
        case Split(_, key, _, _):
            older, younger = split(_active(s, key).candidate.prs)
            return replace(s, active=None, pending=(older, younger, *s.pending[1:]))
        case Returned(_, pr, head, _, _, _):
            rest = tuple(g for g in (tuple(n for n in g if n != pr) for g in s.pending) if g)
            alone = s.active is not None and s.active.candidate.prs == (pr,)
            assert s.active is None or alone, "only a change that was tested alone, or none, is active"
            return replace(s, active=None, pending=rest, returned=s.returned | {(pr, head)})
        case Stale(_, key, _):
            _active(s, key)
            return replace(s, active=None)
        case Halted(_, why):
            return replace(s, halted=why)
        case Resumed():
            return replace(s, halted=None)
    assert_never(line)


def _active(s: State, key: str) -> Active:
    assert s.active is not None and s.active.candidate.key == key, f"{key} isn't the active candidate"
    return s.active


def fold(journal: Iterable[Line]) -> State:
    s = State()
    for line in journal:
        s = step(s, line)
    return s


# ---------------------------------------------------------------------------------------------------------------
# The decision.

@dataclass(frozen=True)
class Wait:
    until: float | None                  # None: for an event, not for the clock


@dataclass(frozen=True)
class Start:
    form: Form


@dataclass(frozen=True)
class Build:
    members: tuple[Entry, ...]


@dataclass(frozen=True)
class Test:
    attempt: int


@dataclass(frozen=True)
class Merge:
    run: str


@dataclass(frozen=True)
class Confirm:
    merge: str


@dataclass(frozen=True)
class Halve:
    run: str
    why: str


@dataclass(frozen=True)
class Return:
    member: Member
    run: str
    why: str


@dataclass(frozen=True)
class Drop:
    why: str


@dataclass(frozen=True)
class Skip:                              # nobody of the first group can go any more
    pass


@dataclass(frozen=True)
class Halt:
    why: str


Action = Wait | Start | Build | Test | Merge | Confirm | Halve | Return | Drop | Skip | Halt


def offered(s: State, w: World) -> dict[int, Entry]:
    return {n: e for n, e in w.entries.items() if n not in s.landed and (n, e.head) not in s.returned}


def still_valid(s: State, c: Candidate, w: World) -> str | None:
    """Why the candidate no longer is what would be tested now, or None."""
    if w.main != c.base:
        return f"main moved from {c.base[:10]} to {w.main[:10]}"
    if w.policy != c.policy:
        return "the rules or the workflow changed"
    now = offered(s, w)
    for m in c.members:
        e = now.get(m.pr)
        if e is None:
            return f"#{m.pr} was withdrawn, held or lost its readiness"
        if e.head != m.head:
            return f"#{m.pr} has another head"
        if e.review != m.review:
            return f"#{m.pr} has another review"
    return None


def decide(s: State, w: World, now: float, params: Params, joins: Joins) -> Action:
    if s.active is not None and s.active.landing:        # before anything else: what became of the merge request?
        if w.landed_as is not None:
            return Confirm(w.landed_as)
    if s.halted is not None:
        return Wait(None)
    if w.red is not None:
        return Halt(f"main is red: {w.red}")
    if s.active is None:
        if late := s.landed & w.still_open:              # every change is reconciled before the next batch
            until = s.settled + RECONCILE
            return Wait(until) if now < until else Halt(f"#{min(late)} is on main and its pull request isn't shown as merged")
        if s.pending:
            offer, have = offered(s, w), set(s.landed)
            members: list[Entry] = []
            for n in s.pending[0]:                       # no new arrivals; a dependant goes only behind what it needs
                e = offer.get(n)
                if e is None or not e.needs <= have or members and (e.alone is not None or joins(tuple(members), e) is not None):
                    continue                             # an entry with a new head is judged as a new one: it goes back to the queue
                members.append(e)
                have.add(n)
                if e.alone is not None:
                    break
            return Build(tuple(members)) if members else Skip()
        f = form(offered(s, w).values(), now, params, s.landed, s.passed, joins)
        return Wait(None) if f is None else Wait(f.until) if isinstance(f, Fill) else Start(f)
    a, c = s.active, s.active.candidate
    if (why := still_valid(s, c, w)) is not None:
        # An unanswered merge request, and the candidate isn't on `main`: it can still arrive. A person looks.
        return Halt(f"a merge request without an answer, and {why}") if a.landing else Drop(why)
    if a.refused is not None:
        return Halt(f"the merge was refused, and nothing had changed: {a.refused}")
    v = w.verdict
    if a.attempt == 0 or (v is None and not a.landing):
        return Test(1 if a.attempt == 0 else a.attempt)
    if v is None or v.kind == "running":
        return Wait(None)
    if v.commit != c.commit:
        return Halt(f"the run {v.run} is about {v.commit[:10]} and not about the candidate")
    if v.kind == "green":
        if missing := set(c.checks) - v.passed:
            return Halt(f"a green run without {sorted(missing)[0]}")
        return Merge(v.run)
    if v.kind == "transient":
        return Test(a.attempt + 1) if a.attempt <= params.retries else Halt(f"again a transient failure: {v.why}")
    if v.kind == "product":
        return Return(c.members[0], v.run, v.why) if len(c.members) == 1 else Halve(v.run, v.why)
    return Halt(f"{v.kind}: {v.why or v.run}")           # cancelled, missing or unknown: not more jobs, a person


# ---------------------------------------------------------------------------------------------------------------
# The effects.

@dataclass(frozen=True)
class Conflict:
    pr: int
    why: str


@dataclass(frozen=True)
class Merged:
    commit: str


@dataclass(frozen=True)
class Refused:
    why: str


class Hub(Protocol):
    """What the model needs of a host. `test` and `merge` may be asked again for the same thing and then do nothing new."""
    def observe(self, active: Active | None) -> World: ...
    def build(self, base: str, members: tuple[Entry, ...], policy: str) -> Candidate | Conflict: ...
    def test(self, candidate: Candidate, attempt: int) -> None: ...
    def merge(self, candidate: Candidate, expected_base: str) -> Merged | Refused:
        """Moves `main` from `expected_base` to the candidate in one step, or does nothing. An answer that is lost is an
        exception: the caller then knows nothing."""


class Journal(Protocol):
    def read(self) -> Sequence[Line]: ...
    def write(self, line: Line) -> None: ...


def advance(hub: Hub, journal: Journal, now: float, params: Params, joins: Joins) -> Action:
    """One step. It may be stopped anywhere and begun again: the state is the journal's, and `test` and `merge` are
    announced first. An announced effect whose result isn't known is looked up, never assumed."""
    s = fold(journal.read())
    w = hub.observe(s.active)
    action = decide(s, w, now, params, joins)
    c = None if s.active is None else s.active.candidate
    match action:
        case Wait():
            pass
        case Start(f):
            journal.write(Formed(now, tuple(e.pr for e in f.members), tuple(sorted(f.passed))))
        case Skip():
            for n in s.pending[0]:
                journal.write(Returned(now, n, "", w.main, "", "no longer offered, or what it needs didn't land"))
        case Build(members):
            built = hub.build(w.main, members, w.policy)
            if isinstance(built, Conflict):
                head = next(e.head for e in members if e.pr == built.pr)
                journal.write(Returned(now, built.pr, head, w.main, "", f"conflict: {built.why}"))
            else:
                assert built.base == w.main and built.prs == tuple(e.pr for e in members)
                journal.write(Built(now, built))
        case Test(attempt):
            assert c is not None and s.active is not None
            if attempt == s.active.attempt + 1:
                journal.write(Testing(now, c.key, attempt))
            hub.test(c, attempt)
        case Merge(run):
            assert c is not None and w.main == c.base, "rule 1"
            if s.active is not None and not s.active.landing:
                journal.write(Landing(now, c.key, run))
            answer = hub.merge(c, c.base)
            journal.write(Landed(now, c.key, answer.commit) if isinstance(answer, Merged) else NotMerged(now, c.key, answer.why))
        case Confirm(merge):
            assert c is not None
            journal.write(Landed(now, c.key, merge))
        case Halve(run, why):
            assert c is not None
            journal.write(Split(now, c.key, run, why))
        case Return(m, run, why):
            journal.write(Returned(now, m.pr, m.head, w.main, run, why))
        case Drop(why):
            assert c is not None
            journal.write(Stale(now, c.key, why))
        case Halt(why):
            if s.halted is None:
                journal.write(Halted(now, why))
        case _:
            assert_never(action)
    return action


def most_tests(n: int) -> int:
    """A batch of n is a binary tree with at most n leaves, and every inner node has two children: n leaves and n - 1
    inner nodes. Each node is tested once if nothing goes stale and nothing is retried."""
    assert n >= 1
    return 2 * n - 1
