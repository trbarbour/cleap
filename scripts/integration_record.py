#!/usr/bin/env python3
"""The integration record of a change, and the queue's rules on it (step I11, doc/TASK-I11.md K1 to K3, K9;
doc/CHECKS.md rule 5). All of it is pure: what is read from GitHub and written there is in `scripts/integrate.py`.

The record is a list of events that the integrator's script keeps in one comment of its own on the pull request, in
the order they happened. `scripts/integrate.py` writes it and reads it back; `scripts/merge-log.py` reads the same
events, so the two never compute a time twice. **The record is a clock and never a permission**: before each merge
`integrate.py` still looks at every check and at Codex's state itself.

- `Ready` (K1): the change became ready, that is, some commit that carries the reviewed change had every required
  check green and the review state was clean. It is written once. A refresh that keeps the review (a clean merge of
  `main`, or one that differs only in regenerated files) leaves it in force; after an edit, or a conflict resolved
  by hand, it no longer applies and the change becomes ready anew.
- `Selected`, `MainWait`, `Refreshed`, `Landed`: what the queue did, so that a wait for `main`'s run is counted only
  when the queue waited for it (K2).
- `Blocked`, `Unblocked`, `Overtaken` (K3): what kept a ready change from being next.
- `OvertakeCost` (step I13, Q5): what being overtaken was expected to cost this change, noted when it was chosen.
- `Planned`, `PlanEnded` (step I12, L10): the change must wait for another one, noted when the integrator registers it,
  ready or not; and when that other one was closed. The time spent so is not time in the queue.
- `LookThrown`, `AnswerLost` (step I13, Q1, Q3): the last look before the merge had to be made again, or the answer to the
  merge request never came.
- `Shadow` (K6, K7): a trial build of this change on top of the front one, which decides nothing.

Usage: scripts/integration_record.py --self-test
"""
from __future__ import annotations

import json
import re
import sys
import types
import typing
from collections.abc import Collection, Iterable, Mapping, Sequence
from dataclasses import dataclass, fields, replace
from datetime import datetime, timedelta, timezone
from typing import Any, Final, Literal

Carries = Literal["same head", "clean refresh", "regenerated refresh"]


@dataclass(frozen=True)
class Ready:
    at: datetime               # the later of the two below (and of leaving draft)
    recorded: datetime         # when the script wrote it
    head: str                  # the commit whose checks were green
    reviewed: str              # the commit that the clean receipt names
    receipt: str               # the receipt's address on GitHub
    receipt_at: datetime
    checks_at: datetime
    required: tuple[str, ...]  # the checks that passed on `head`, by name
    carries: Carries           # why the review of `reviewed` holds for `head`


@dataclass(frozen=True)
class Selected:
    at: datetime
    main: str
    head: str


@dataclass(frozen=True)
class MainWait:
    at: datetime
    until: datetime


@dataclass(frozen=True)
class Refreshed:
    at: datetime
    main: str
    head: str
    kind: str


@dataclass(frozen=True)
class Landed:
    at: datetime
    merge: str


@dataclass(frozen=True)
class Blocked:
    at: datetime
    by: str


@dataclass(frozen=True)
class Unblocked:
    at: datetime


@dataclass(frozen=True)
class Overtaken:
    at: datetime
    by: int
    reason: str | None         # None: a departure from age without a reason


@dataclass(frozen=True)
class OvertakeCost:
    """Estimates, from the import graph and the rounds before; None where they couldn't be made. The modules to rebuild
    in both orders: `by` and then this change, or this change and then `by`."""
    at: datetime
    by: int
    reason: str | None
    left_min: int              # what is left of this change's 45 minutes from readiness to landing
    lands_in_min: int | None   # when it would land if it goes second, its own refresh included
    by_first: int | None
    this_second: int | None
    this_first: int | None
    by_second: int | None


@dataclass(frozen=True)
class Planned:
    at: datetime
    on: int                    # the pull request to wait for


@dataclass(frozen=True)
class PlanEnded:
    at: datetime               # when that one landed or was closed
    on: int


@dataclass(frozen=True)
class LookThrown:
    at: datetime
    why: str
    paused_s: int              # how long reads of that look waited for GitHub


@dataclass(frozen=True)
class AnswerLost:
    at: datetime
    found: str                 # what the pull request then showed


@dataclass(frozen=True)
class Shadow:
    at: datetime
    front: int
    front_head: str
    head: str                  # this change's head that the shadow took
    commit: str
    tree: str
    branch: str


Event = Ready | Selected | MainWait | Refreshed | Landed | Blocked | Unblocked | Overtaken | OvertakeCost | Planned | PlanEnded \
    | LookThrown | AnswerLost | Shadow
EVENTS: Final[Mapping[str, type[Event]]] = {c.__name__: c for c in typing.get_args(Event)}


# ---------------------------------------------------------------------------------------------------------------
# The record as text.

MARK: Final = "<!-- cleap-integration-record:v1"
BODY: Final = re.compile(re.escape(MARK) + r"\n(.*?)\n-->", re.S)
FOOTER: Final = "\n\n---\n_Generated by [Claude Code](https://claude.ai/code)_"


class RecordError(ValueError):
    pass


def stamp(t: datetime) -> str:
    return t.astimezone(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def parse_time(s: str) -> datetime:
    return datetime.fromisoformat(s.replace("Z", "+00:00"))


def encode(e: Event) -> dict[str, Any]:
    out: dict[str, Any] = {"event": type(e).__name__}
    for f in fields(e):
        v = getattr(e, f.name)
        out[f.name] = stamp(v) if isinstance(v, datetime) else list(v) if isinstance(v, tuple) else v
    return out


def decode(d: Any) -> Event:
    """Strict: an unknown event, a missing or an extra field, or a value of another type is an error."""
    if not isinstance(d, dict) or d.get("event") not in EVENTS:
        raise RecordError(f"not an event: {d!r}")
    cls = EVENTS[d["event"]]
    hints = typing.get_type_hints(cls)
    if set(d) != set(hints) | {"event"}:
        raise RecordError(f"{d['event']}: fields {sorted(set(d) - {'event'})}, expected {sorted(hints)}")
    values: dict[str, Any] = {}
    for name, t in hints.items():
        v = d[name]
        if t is datetime:
            ok = isinstance(v, str)
            v = parse_time(v) if ok else v
        elif t == tuple[str, ...]:
            ok = isinstance(v, list) and all(isinstance(x, str) for x in v)
            v = tuple(v) if ok else v
        elif typing.get_origin(t) is Literal:
            ok = v in typing.get_args(t)
        elif typing.get_origin(t) is types.UnionType:
            ok = isinstance(v, typing.get_args(t))
        else:
            ok = isinstance(v, t) and not isinstance(v, bool)
        if not ok:
            raise RecordError(f"{d['event']}.{name}: {v!r}")
        values[name] = v
    return cls(**values)


def render(events: Sequence[Event]) -> str:
    """The comment. The events stand in an HTML comment, so `>` and `@` are escaped (it can't end early, and no text
    in it notifies anyone); below it one line for a reader."""
    data = json.dumps([encode(e) for e in events]).replace(">", "\\u003e").replace("@", "\\u0040")
    said: list[str] = []
    for e in events:
        if isinstance(e, Ready):
            said.append(f"ready {stamp(e.at)} (checks on `{e.head[:10]}`, review of `{e.reviewed[:10]}`)")
        elif isinstance(e, Overtaken):
            said.append(f"overtaken by {e.by}")
        elif isinstance(e, OvertakeCost):
            lands = "unknown" if e.lands_in_min is None else f"about {e.lands_in_min} min"
            said.append(f"{e.by} chosen before it: {e.left_min} min were left, to land second {lands}")
        elif isinstance(e, Blocked):
            said.append(f"blocked {stamp(e.at)}")
        elif isinstance(e, Unblocked):
            said.append(f"unblocked {stamp(e.at)}")
        elif isinstance(e, Planned):
            said.append(f"to wait for {e.on}, planned {stamp(e.at)}")
        elif isinstance(e, PlanEnded):
            said.append(f"{e.on} closed {stamp(e.at)}")
        elif isinstance(e, LookThrown):
            said.append(f"last look made again {stamp(e.at)}")
        elif isinstance(e, AnswerLost):
            said.append(f"no answer to the merge request {stamp(e.at)}")
        elif isinstance(e, Landed):
            said.append(f"landed {stamp(e.at)}")
    return (f"{MARK}\n{data}\n-->\nIntegration record, kept by `scripts/integrate.py` (`doc/CHECKS.md`, rule 5): "
            f"{'; '.join(said) or 'no event yet'}.{FOOTER}")


def parse(body: str) -> tuple[Event, ...] | None:
    """The events of a comment; None when it is not a record."""
    if not body.startswith(MARK):
        return None
    m = BODY.match(body)
    if m is None:
        raise RecordError("a record without its end")
    try:
        data = json.loads(m.group(1))
    except ValueError as e:
        raise RecordError(f"a record that is not JSON: {e}") from e
    if not isinstance(data, list):
        raise RecordError("a record that is not a list")
    return tuple(decode(d) for d in data)


# ---------------------------------------------------------------------------------------------------------------
# K1: readiness.

@dataclass(frozen=True)
class Receipt:
    """One verdict of Codex on the change."""
    at: datetime
    sha: str | None   # the commit it names (possibly short); None when it names none
    clean: bool
    ref: str = ""     # its address


def names(receipt: Receipt, shas: Collection[str]) -> bool:
    s = receipt.sha
    return s is not None and len(s) >= 7 and any(x.startswith(s) for x in shas)


def review_events(receipts: Iterable[Receipt], shas: Collection[str]) -> list[Receipt]:
    """The receipts that bear on the change as it stands: every finding, on whichever commit, and the clean ones that
    name one of `shas` (the reviewed change and its refreshes). A clean receipt on an older head says nothing."""
    return sorted((r for r in receipts if not r.clean or names(r, shas)), key=lambda r: r.at)


def clean_since(receipts: Iterable[Receipt], shas: Collection[str], until: datetime | None = None) -> Receipt | None:
    """The receipt that began the present clean state: the first clean one after the last finding. None: not clean."""
    since: Receipt | None = None
    for r in review_events(receipts, shas):
        if until is None or r.at <= until:
            since = (since or r) if r.clean else None
    return since


@dataclass(frozen=True)
class Tested:
    """A commit that carries the reviewed change, with when all its required checks had passed (None: they haven't)."""
    sha: str
    kind: Carries                    # "same head" for the reviewed change itself, else how it was refreshed
    passed: datetime | None
    checks: tuple[str, ...] = ()


def ready_event(segment: Sequence[Tested], receipts: Iterable[Receipt], recorded: datetime,
                undrafted: datetime | None = None, until: datetime | None = None) -> Ready | None:
    """K1. `segment`: the last commit that changed the change (a commit of its own, an edited merge or a conflict
    resolved by hand), then its refreshes that keep the review. Ready from the first moment when one of these had
    every check green and the review state was clean; None when it isn't."""
    review = clean_since(receipts, [t.sha for t in segment], until)
    green = [t for t in segment if t.passed is not None and (until is None or t.passed <= until)]
    if review is None or not green:
        return None
    first = min(green, key=lambda t: t.passed or recorded)
    assert first.passed is not None and review.sha is not None
    reviewed = next(t.sha for t in segment if t.sha.startswith(review.sha))
    at = max(t for t in (first.passed, review.at, undrafted) if t is not None)
    return Ready(at, recorded, first.sha, reviewed, review.ref, review.at, first.passed, tuple(sorted(set(first.checks))),
                 "same head" if first.sha == reviewed else first.kind if first.kind != "same head" else "clean refresh")


def ready_of(events: Iterable[Event], segment: Collection[str]) -> Ready | None:
    """The `Ready` in force: the last one whose head is among the commits that carry the change as it stands."""
    return next((e for e in reversed(list(events)) if isinstance(e, Ready) and e.head in segment), None)


def last_ready(events: Iterable[Event]) -> Ready | None:
    """The newest `Ready`, in force or not: it names the interval that a new event falls in."""
    return next((e for e in reversed(list(events)) if isinstance(e, Ready)), None)


# ---------------------------------------------------------------------------------------------------------------
# K3: the order.

def overtakes_of(events: Sequence[Event]) -> tuple[Overtaken, ...]:
    """The times that the change was passed over since it last became ready."""
    last = max((i for i, e in enumerate(events) if isinstance(e, Ready)), default=-1)
    return tuple(e for e in events[last + 1:] if isinstance(e, Overtaken))


def block_of(events: Iterable[Event]) -> str | None:
    """What blocks the change, by its record."""
    by: str | None = None
    for e in events:
        by = e.by if isinstance(e, Blocked) else None if isinstance(e, Unblocked) else by
    return by


def note_block(events: Sequence[Event], blocked: str | None, at: datetime) -> tuple[Event, ...]:
    """The record after seeing the change blocked by `blocked` (None: not blocked). Its `Ready` is untouched."""
    was = block_of(events)
    if was == blocked:
        return tuple(events)
    return (*events, Unblocked(at) if blocked is None else Blocked(at, blocked))


def plans_open(events: Iterable[Event]) -> list[int]:
    """The changes that this one still waits for, by its record."""
    out: list[int] = []
    for e in events:
        if isinstance(e, Planned):
            out.append(e.on)
        elif isinstance(e, PlanEnded):
            out.remove(e.on)
    return out


def note_plans(events: Sequence[Event], planned: Iterable[int], closed: Mapping[int, datetime], at: datetime) -> tuple[Event, ...]:
    """L10. The record after the integrator said which changes this one waits for (`planned`), and GitHub which of them
    are closed, and when. Each is noted once; one that is closed already is no wait."""
    out = list(events)
    ever = {e.on for e in out if isinstance(e, Planned)}
    out += [Planned(at, on) for on in dict.fromkeys(planned) if on not in ever and on not in closed]
    out += [PlanEnded(closed[on], on) for on in plans_open(events) if on in closed]
    return tuple(out)


def first_ready(events: Iterable[Event]) -> Ready | None:
    """The first `Ready` of the record: an edit since may have made the change ready anew (L11: both clocks)."""
    return next((e for e in events if isinstance(e, Ready)), None)


def plan_spans(events: Iterable[Event], until: datetime) -> list[tuple[datetime, datetime]]:
    """When the change waited for another one that was planned first: as planned, or (records before step I12, and what
    the queue saw) as blocked by a pull request."""
    out: list[tuple[datetime, datetime]] = []
    since: dict[str, datetime] = {}

    def end(key: str, at: datetime) -> None:
        if key in since:
            out.append((since.pop(key), at))
    for e in events:
        if isinstance(e, Planned):
            since.setdefault(f"plan {e.on}", e.at)
        elif isinstance(e, PlanEnded):
            end(f"plan {e.on}", e.at)
        elif isinstance(e, (Blocked, Unblocked)):
            end("block", e.at)
            if isinstance(e, Blocked) and re.fullmatch(r"PR \d+", e.by):
                since["block"] = e.at
    return out + [(a, until) for a in since.values()]


@dataclass(frozen=True)
class Waiting:
    """An open change as the queue sees it at a selection."""
    pr: int
    ready: datetime | None          # None: not ready
    overtaken: int = 0
    blocked: str | None = None
    documents: bool = False         # documents only: it lands between two tests


@dataclass(frozen=True)
class Pick:
    pr: int
    passes: tuple[int, ...]         # the older ready changes it goes before, each an overtake once it lands
    reason: str | None


@dataclass(frozen=True)
class Halt:
    why: str


def pick(waiting: Sequence[Waiting], allowed: Collection[int], by_hand: int | None,
         ahead: Mapping[int, str]) -> Pick | Halt | None:
    """K3. The next change: the oldest ready one that is not blocked, unless a change of `ahead` (with the reason: others
    depend on it) is ready, or `by_hand` names it. Before them all goes the oldest one of documents only: it lands between
    two tests, and its landing is no overtake (Tim, 26 December). `allowed`: the changes this run may land. A change that goes before
    an older one that is ready and not blocked overtakes it; one overtake for each change, the second halts the
    queue, and so does a change named by hand that is blocked. None: nothing to land."""
    age = {w.pr: (w.ready, w.pr) for w in waiting if w.ready is not None and w.blocked is None}
    mine = sorted((p for p in age if p in allowed), key=lambda p: age[p])
    documents = {w.pr for w in waiting if w.documents}
    if by_hand is not None:
        chosen = by_hand
        by = next((w.blocked for w in waiting if w.pr == chosen), None)
        if by is not None:
            return Halt(f"PR {chosen} is blocked by {by}")
    else:
        if not mine:
            return None
        chosen = next((p for p in mine if p in documents), next((p for p in mine if p in ahead), mine[0]))
    if chosen in documents:
        return Pick(chosen, (), None)
    older = tuple(sorted((p for p in age if p != chosen and (chosen not in age or age[p] < age[chosen])),
                         key=lambda p: age[p]))
    twice = [w.pr for w in waiting if w.pr in older and w.overtaken >= 1]
    if twice:
        return Halt(f"PR {chosen} would be the second change to overtake {', '.join(f'PR {p}' for p in twice)}: land "
                    f"PR {older[0]} first, or say what blocks it (--blocked)")
    return Pick(chosen, older, ahead.get(chosen) if older else None)


# I13 Q5, Q6: what an overtake may cost. The aim is nine in ten landed within this time from readiness (N3).
ALLOWANCE: Final = timedelta(minutes=45)


def allowance_left(ready: datetime, at: datetime) -> int:
    return round((ready + ALLOWANCE - at).total_seconds() / 60)


def refuse_overtake(this: int, cost: OvertakeCost) -> Halt | None:
    """Q6: without a reason, a change may go before an older ready one only if that one still lands within its time. An
    estimate that couldn't be made shows nothing, so then a reason is needed too. (A change that waits for the other
    one is blocked, not overtaken.)"""
    if cost.reason is not None or (cost.lands_in_min is not None and cost.lands_in_min <= cost.left_min):
        return None
    lands = "can't be estimated" if cost.lands_in_min is None else f"would take about {cost.lands_in_min} minutes"
    return Halt(f"PR {this} has {cost.left_min} of its 45 minutes left, and to land after PR {cost.by} {lands}: land PR {this} "
                f"first, or give the reason (--ahead {cost.by}:REASON)")


# ---------------------------------------------------------------------------------------------------------------
# K2, K9: runs on heads that were replaced.

def head_was_used(head: str, segment: Collection[str], receipts: Iterable[Receipt], events: Iterable[Event]) -> bool:
    """Whether a review or a required check refers to the head: a receipt names it, a `Ready` holds it, or it carries
    the change as it stands (a refresh on top of it keeps its review and its once-only checks)."""
    return (head in segment or any(names(r, [head]) for r in receipts)
            or any(isinstance(e, Ready) and head in (e.head, e.reviewed) for e in events))


# ---------------------------------------------------------------------------------------------------------------

def self_test() -> int:
    def T(hm: str) -> datetime:
        return datetime(2026, 12, 22, int(hm[:2]), int(hm[3:]), tzinfo=timezone.utc)

    # T1: the last round, from what GitHub gave on 22 December (doc/integration/merge-log.md section 3.8). Each change
    # merged `main` once by hand to convert to I10, which is a new change, and was refreshed cleanly later.
    def one(segment: list[tuple[str, Carries, str | None]], receipts: list[tuple[str, str, bool]]) -> Ready | None:
        return ready_event([Tested(s, k, None if t is None else T(t), ("all green",)) for s, k, t in segment],
                           [Receipt(T(t), s, c) for t, s, c in receipts], T("08:00"))
    r296 = one([("f64bdf19e", "same head", "04:50"), ("29eb1b509", "clean refresh", "05:10")],
               [("03:46", "23f9afb9b", True), ("04:00", "f61b731ad", True), ("04:44", "f64bdf19e", True)])
    r298 = one([("2d4d3e703", "same head", "04:53"), ("ad48a819a", "clean refresh", "05:32")],
               [("04:44", "2d4d3e703", True)])
    r299 = one([("e2603fff1", "same head", "04:45"), ("78d60419d", "clean refresh", "06:30")],
               [("04:02", "a4079e1ff", False), ("04:11", "e9d0c0007", False), ("04:21", "c2b579fa8", True),
                ("04:36", "e2603fff1", True)])
    # 300: the converted head's own run never finished; a clean merge of `main` on top of it was the first green one.
    r300 = one([("771b1e013", "same head", None), ("bb958d80f", "clean refresh", "05:18"),
                ("dd7371469", "clean refresh", "05:54")], [("04:57", "bb958d80f", True)])
    got = [None if r is None else r.at for r in (r296, r298, r299, r300)]
    assert got == [T("04:50"), T("04:53"), T("04:45"), T("05:18")], got
    assert r300 is not None and r300.carries == "same head" and r300.head == "bb958d80f"

    # The rule's edges: a finding on any head ends the clean state; a clean receipt on an older head is nothing; the
    # review can be last; a draft isn't ready before it leaves draft; what came after the landing doesn't count.
    seg = [Tested("a" * 40, "same head", T("10:00")), Tested("b" * 40, "clean refresh", T("10:30"))]
    ok = Receipt(T("09:00"), "a" * 10, True, "url")
    r = ready_event(seg, [ok], T("11:00"))
    assert r is not None and (r.at, r.head, r.reviewed, r.carries) == (T("10:00"), "a" * 40, "a" * 40, "same head")
    assert ready_event(seg, [ok, Receipt(T("09:30"), "c" * 40, False)], T("11:00")) is None
    assert ready_event(seg, [Receipt(T("09:00"), "c" * 40, True)], T("11:00")) is None
    late = ready_event(seg, [Receipt(T("10:10"), "a" * 40, True)], T("11:00"))
    assert late is not None and late.at == T("10:10")
    assert ready_event([replace(seg[0], passed=None), seg[1]], [ok], T("11:00"), until=T("10:20")) is None
    carried = ready_event([replace(seg[0], passed=None), seg[1]], [ok], T("11:00"))
    assert carried is not None and (carried.at, carried.carries) == (T("10:30"), "clean refresh")
    out = ready_event(seg, [ok], T("11:00"), undrafted=T("10:45"))
    assert out is not None and out.at == T("10:45")

    # A record survives the comment, whatever a reason says; a comment that isn't one, or that was altered, does not pass.
    events: tuple[Event, ...] = (r, Blocked(T("10:05"), "PR 7 --> @x"), Unblocked(T("10:06")), Overtaken(T("10:07"), 8, None),
                                 OvertakeCost(T("10:07"), 8, None, 38, None, 1, 2, 3, 4), Selected(T("10:08"), "m", "h"), MainWait(T("10:08"), T("10:09")),
                                 Refreshed(T("10:09"), "m", "h2", "clean"), Landed(T("10:40"), "z"),
                                 Planned(T("09:50"), 5), PlanEnded(T("10:12"), 5),
                                 LookThrown(T("10:30"), "a read had to pause", 35), AnswerLost(T("10:31"), "not merged"),
                                 Shadow(T("10:20"), 1, "f", "n", "c", "t", "shadow/1-2"))
    assert {type(e) for e in events} == set(typing.get_args(Event)), "the self-test must cover every event"
    body = render(events)
    assert parse(body) == events and body.count("-->") == 1 and "@" not in body
    assert parse("a comment that quotes\n" + body) is None
    for bad in (body.replace('"by": 8', '"by": "8"', 1), body.replace('"event": "Landed"', '"event": "Merged"'),
                body.replace('"until"', '"end"'), body.replace("same head", "trust me"), MARK + "\n[]"):
        assert bad != body
        try:
            parse(bad)
        except RecordError:
            continue
        raise AssertionError(f"accepted an altered record: {bad[:200]}")

    # T2: a refresh that keeps the review keeps the age; an edit doesn't.
    assert ready_of(events, ["a" * 40, "b" * 40]) == r and ready_of(events, ["d" * 40]) is None

    # T2: the order. Oldest first; a younger one by hand overtakes, without a reason too; the second overtake halts.
    ws = [Waiting(1, T("10:00")), Waiting(2, T("10:05")), Waiting(3, T("10:10")), Waiting(4, None)]
    every = {1, 2, 3, 4}
    assert pick(ws, every, None, {}) == Pick(1, (), None)
    assert pick(ws, every, 3, {}) == Pick(3, (1, 2), None)
    assert pick(ws, every, 4, {}) == Pick(4, (1, 2, 3), None)
    assert pick(ws, every, None, {3: "1 and 2 build on it"}) == Pick(3, (1, 2), "1 and 2 build on it")
    assert pick(ws, every, None, {1: "x"}) == Pick(1, (), None)
    once = [replace(ws[0], overtaken=1), *ws[1:]]
    assert isinstance(pick(once, every, 3, {}), Halt) and isinstance(pick(once, every, None, {3: "x"}), Halt)
    assert pick(once, every, None, {}) == Pick(1, (), None)
    # Documents only: before the older ones, before one of `ahead`, before one that was overtaken already, and nobody is
    # overtaken by it. It still has to be ready, free of a block and this run's own. Between two such changes, age decides.
    paper = [once[0], ws[1], replace(ws[2], documents=True), Waiting(5, T("10:15"), documents=True), ws[3]]
    assert pick(paper, {*every, 5}, None, {2: "x"}) == Pick(3, (), None) == pick(paper, every, 3, {})
    assert pick(paper, {1, 2, 5}, None, {}) == Pick(5, (), None) and pick(paper, {1, 2}, None, {}) == Pick(1, (), None)
    assert pick([*paper[:2], replace(paper[2], blocked="PR 9")], every, None, {}) == Pick(1, (), None)
    assert pick([*paper[:2], replace(paper[2], ready=None)], every, None, {}) == Pick(1, (), None)
    assert isinstance(pick([replace(paper[2], blocked="PR 9")], every, 3, {}), Halt)
    # I13 T4: an overtake that would use up the older one's time needs a reason; so does one whose cost isn't known.
    cost = OvertakeCost(T("10:20"), 3, None, allowance_left(T("10:00"), T("10:20")), 24, 400, 200, 200, 400)
    assert cost.left_min == 25 and refuse_overtake(1, cost) is None
    for dear in (replace(cost, lands_in_min=26), replace(cost, lands_in_min=None), replace(cost, left_min=-3, lands_in_min=2)):
        assert isinstance(refuse_overtake(1, dear), Halt) and refuse_overtake(1, replace(dear, reason="1 builds on it")) is None
    # A blocked change is passed without being overtaken, and is first again when the block ends.
    held = [replace(ws[0], blocked="PR 9"), *ws[1:]]
    assert pick(held, every, None, {}) == Pick(2, (), None)
    assert isinstance(pick(held, every, 1, {}), Halt), "a blocked change named by hand must not land"
    assert pick(held, {1}, None, {}) is None and pick([], every, None, {}) is None
    # An older ready change that this run may not land is overtaken all the same.
    assert pick(ws, {2, 3}, None, {}) == Pick(2, (1,), None)
    noted = note_block((r,), "PR 9", T("10:02"))
    assert noted == (r, Blocked(T("10:02"), "PR 9")) and note_block(noted, "PR 9", T("10:03")) == noted
    ended = note_block(noted, None, T("10:04"))
    assert ended[-1] == Unblocked(T("10:04")) and ready_of(ended, ["a" * 40]) == r and block_of(ended) is None
    passed = Overtaken(T("10:07"), 8, None)
    assert overtakes_of((r, passed)) == (passed,) and overtakes_of((r, passed, r)) == ()   # ready anew: a new count

    # I12 T-L10: a prerequisite is noted once, before the change is ready too, and ends when the other one was closed.
    plan = note_plans((), [310], {}, T("09:00"))
    assert plan == (Planned(T("09:00"), 310),) and note_plans(plan, [310], {}, T("09:05")) == plan
    done = note_plans((*plan, r), [310], {310: T("10:29")}, T("10:31"))
    assert done == (*plan, r, PlanEnded(T("10:29"), 310)) and note_plans(done, [310], {310: T("10:29")}, T("10:40")) == done
    assert note_plans((), [310], {310: T("08:00")}, T("09:00")) == () and first_ready(done) == r
    assert plan_spans(done, T("11:00")) == [(T("09:00"), T("10:29"))] and plan_spans(plan, T("11:00")) == [(T("09:00"), T("11:00"))]
    # 309, as recorded on 22 December: blocked by 310; a conflict with main is no prerequisite.
    assert plan_spans((Blocked(T("09:55"), "PR 310"), Unblocked(T("10:29")), Blocked(T("10:30"), "a conflict with main")),
                      T("10:41")) == [(T("09:55"), T("10:29"))]

    # K9: which replaced heads something still refers to.
    assert head_was_used("a" * 40, [], [ok], []) and head_was_used("e" * 40, ["e" * 40], [], [])
    assert head_was_used("a" * 40, [], [], [r]) and not head_was_used("e" * 40, ["a" * 40], [ok], [r])
    print("integration-record: self-test passed (readiness of the last round, the record's text, the order)")
    return 0


if __name__ == "__main__":
    if sys.argv[1:] != ["--self-test"]:
        print(__doc__, file=sys.stderr)
        sys.exit(2)
    sys.exit(self_test())
