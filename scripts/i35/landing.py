#!/usr/bin/env python3
"""Step I35, section 3: how a tested batch can become `main` in one transition. **It lands nothing.**

An offline model (doc/TASK-I35.md, section 3). Nothing here talks to GitHub, and the integration queue reads none of it.

    build        the candidate: the base, then each exact head in order, one merge commit each
    PATHS        ways to land it, each as the reads and the write that the host makes, on a real local repository
    race         one landing with one competing event at one point of it
    judge        what the landing came to, from the repository alone: atomic, refused, or an incident
    reconcile    which of the batch's changes may be reported as merged

`REFERENCE` is the specification: git's own update of a branch, which names the value that it expects. What GitHub documents of its own
endpoints, and what it leaves open, is in `Rules`: `Seen` is the unknown that a hosted rehearsal has to settle.

    scripts/i35/landing.py      the table of every path, every event and every point (Markdown)
"""
from __future__ import annotations

import subprocess
import sys
import tempfile
from collections.abc import Callable, Mapping
from dataclasses import dataclass, field
from pathlib import Path
from typing import Final, Literal

sys.dont_write_bytecode = True

IDENTITY: Final = {"GIT_AUTHOR_NAME": "t", "GIT_AUTHOR_EMAIL": "t@example.invalid", "GIT_COMMITTER_NAME": "t",
                   "GIT_COMMITTER_EMAIL": "t@example.invalid", "GIT_AUTHOR_DATE": "2026-12-24T00:00:00Z", "GIT_COMMITTER_DATE": "2026-12-24T00:00:00Z",
                   "GIT_CONFIG_GLOBAL": "/dev/null", "GIT_CONFIG_SYSTEM": "/dev/null", "PATH": "/usr/local/bin:/usr/bin:/bin"}
MAIN: Final = "refs/heads/main"


class Refused(Exception):
    """The host refused; `main` is as it was."""


@dataclass(frozen=True)
class Repo:
    path: Path

    def run(self, *args: str) -> subprocess.CompletedProcess[str]:
        return subprocess.run(["git", *args], cwd=self.path, capture_output=True, text=True, check=False, env=IDENTITY)

    def out(self, *args: str) -> str:
        r = self.run(*args)
        assert r.returncode == 0, f"git {' '.join(args)}: {r.stderr}"
        return r.stdout.strip()

    def tip(self, ref: str = MAIN) -> str:
        return self.out("rev-parse", "--verify", ref)

    def tree(self, commit: str) -> str:
        return self.out("rev-parse", f"{commit}^{{tree}}")

    def parents(self, commit: str) -> tuple[str, ...]:
        return tuple(self.out("show", "-s", "--format=%P", commit).split())

    def reaches(self, commit: str, old: str) -> bool:
        r = self.run("merge-base", "--is-ancestor", old, commit)
        assert r.returncode in (0, 1), r.stderr
        return r.returncode == 0

    def merge(self, first: str, second: str, message: str) -> str:
        """Git's merge of the two as a commit, without a checkout; Refused at a conflict."""
        r = self.run("merge-tree", "--write-tree", first, second)
        if r.returncode == 1:
            raise Refused("a conflict")
        assert r.returncode == 0, r.stderr
        return self.out("commit-tree", r.stdout.split()[0], "-p", first, "-p", second, "-m", message)

    def write(self, new: str, expected: str) -> None:
        """The atomic step: `main` becomes `new` if it still is `expected`."""
        if self.run("update-ref", MAIN, new, expected).returncode != 0:
            raise Refused("main isn't the expected commit")


# ---------------------------------------------------------------------------------------------------------------
# The candidate.

@dataclass(frozen=True)
class Part:
    pr: int
    head: str


@dataclass(frozen=True)
class Candidate:
    base: str
    parts: tuple[Part, ...]        # in the order in which they are merged
    tip: str                       # what the checks ran on
    tree: str                      # and its content


def build(r: Repo, base: str, parts: tuple[Part, ...]) -> Candidate:
    """The same inputs always give the same commit. Refused at a conflict, a change that is empty here, or one that isn't its own:
    a head that reaches another part's head would bring that change under its own name."""
    assert parts and len({p.pr for p in parts}) == len(parts), "a batch holds each change once"
    tip = base
    for i, p in enumerate(parts):
        if r.reaches(tip, p.head):
            raise Refused(f"#{p.pr} is contained already")
        for q in parts[i + 1:]:
            if r.reaches(p.head, q.head):
                raise Refused(f"#{p.pr} contains the later #{q.pr}")
        tip = r.merge(tip, p.head, f"Merge pull request #{p.pr}")
    assert first_parents(r, tip, base) == tuple(p.head for p in reversed(parts))
    return Candidate(base, parts, tip, r.tree(tip))


def first_parents(r: Repo, tip: str, base: str) -> tuple[str, ...]:
    """The second parents on the way from `tip` back to `base` by first parents: the changes it brings, newest first."""
    out = []
    while tip != base:
        ps = r.parents(tip)
        assert len(ps) == 2, f"{tip} is no merge on the way to {base}"
        tip = ps[0]
        out.append(ps[1])
    return tuple(out)


# ---------------------------------------------------------------------------------------------------------------
# The host.

Seen = Literal["at the write", "before"]
Point = Literal["before the last look", "after the last look", "after the rules", "after the merge is made"]
POINTS: Final[tuple[Point, ...]] = ("before the last look", "after the last look", "after the rules", "after the merge is made")


@dataclass(frozen=True)
class Rules:
    """The protection of `main`, so far as it matters here."""
    strict: bool = False           # "Require branches to be up to date before merging"
    exempt: bool = True            # the one who lands is an administrator, and administrators are exempt
    seen: Seen = "before"          # strict's verdict is about the `main` that the write replaces, or about one read earlier. GitHub
                                   # documents neither: unknown


@dataclass
class Host:
    """A stand-in for GitHub on a local repository. `events` happen at their point, once."""
    repo: Repo
    rules: Rules
    heads: dict[int, str]                                     # each change's head now
    branch: str = ""                                          # the candidate's branch now
    withdrawn: set[int] = field(default_factory=set)          # a review taken back, or a hold
    events: dict[Point, Callable[["Host"], None]] = field(default_factory=dict)

    def reach(self, p: Point) -> None:
        event = self.events.pop(p, None)
        if event is not None:
            event(self)


def last_look(h: Host, c: Candidate) -> None:
    """The integrator's own check just before it lands: all that can be read is as it was recorded."""
    h.reach("before the last look")
    if h.repo.tip() != c.base:
        raise Refused("the last look: main moved")
    if any(h.heads[p.pr] != p.head for p in c.parts):
        raise Refused("the last look: a head moved")
    if h.withdrawn & {p.pr for p in c.parts}:
        raise Refused("the last look: a review was withdrawn")
    if h.branch != c.tip:
        raise Refused("the last look: the candidate's branch moved")
    h.reach("after the last look")


def reference(h: Host, c: Candidate) -> None:
    """The specification. The merge is made first; the write names the base."""
    last_look(h, c)
    h.reach("after the rules")
    new = h.repo.merge(c.base, c.tip, "Merge the batch")
    h.reach("after the merge is made")
    h.repo.write(new, c.base)


def merge_endpoint(h: Host, c: Candidate) -> None:
    """`PUT /pulls/N/merge` with `sha` = the tip. The head is pinned. The base isn't: the host merges into the `main` that it finds."""
    last_look(h, c)
    if h.branch != c.tip:
        raise Refused("the head isn't the pinned one")

    def behind(main: str) -> bool:
        return h.rules.strict and not h.rules.exempt and not h.repo.reaches(c.tip, main)
    if behind(h.repo.tip()):
        raise Refused("strict: the candidate is behind main")
    h.reach("after the rules")
    main = h.repo.tip()
    if h.rules.seen == "at the write" and behind(main):
        raise Refused("strict: the candidate is behind main")
    new = h.repo.merge(main, c.tip, "Merge pull request #99")
    h.reach("after the merge is made")
    h.repo.write(new, main)        # never overwrites another landing: GitHub answers "Base branch was modified"


def fast_forward(h: Host, c: Candidate) -> None:
    """`main` is moved to the tip itself by an update that must be a fast-forward (`git push`, or `PATCH /git/refs` without force)."""
    last_look(h, c)
    h.reach("after the rules")
    h.reach("after the merge is made")
    main = h.repo.tip()
    if not h.repo.reaches(c.tip, main):
        raise Refused("not a fast-forward")
    h.repo.write(c.tip, main)


def one_by_one(h: Host, c: Candidate) -> None:
    """Each change by its own merge, under the batch's verdict. Out by the brief; here to show why."""
    last_look(h, c)
    for i, p in enumerate(c.parts):
        if i == 1:
            h.reach("after the rules")
        if h.heads[p.pr] != p.head:
            raise Refused(f"#{p.pr}: the head isn't the pinned one")
        main = h.repo.tip()
        h.repo.write(h.repo.merge(main, p.head, f"Merge pull request #{p.pr}"), main)
    h.reach("after the merge is made")


@dataclass(frozen=True)
class Way:
    name: str
    land: Callable[[Host, Candidate], None]
    rules: Rules = Rules()


REFERENCE: Final = Way("Reference: git's update that names the expected base", reference)
PATHS: Final = (
    REFERENCE,
    Way("Aggregate PR, today's protection", merge_endpoint),
    Way("Aggregate PR, strict, administrators exempt", merge_endpoint, Rules(strict=True)),
    Way("Aggregate PR, strict for all, judged before the write", merge_endpoint, Rules(strict=True, exempt=False)),
    Way("Aggregate PR, strict for all, judged on the base that is written", merge_endpoint, Rules(strict=True, exempt=False, seen="at the write")),
    Way("Fast-forward of main to the tested tip", fast_forward),
    Way("One merge after another", one_by_one),
)

# ---------------------------------------------------------------------------------------------------------------
# The verdict.

Outcome = Literal["landed", "refused", "untested", "partial", "stale"]


def judge(h: Host, c: Candidate, published: tuple[str, ...]) -> Outcome:
    """`published`: every tip that `main` had after the candidate's base and that this landing wrote. Nothing is taken from what the
    landing says of itself. 'untested': a tip whose content isn't the tested one. 'partial': one with some of the batch only.
    'stale': the tested content, but a head had moved or a review was withdrawn before the write."""
    if not published:
        return "refused"
    heads = [p.head for p in c.parts]
    for t in published:
        if len({h.repo.reaches(t, x) for x in heads}) == 2:
            return "partial"
    if any(h.repo.tree(t) != c.tree for t in published):
        return "untested"
    if h.withdrawn & {p.pr for p in c.parts} or any(h.heads[p.pr] != p.head for p in c.parts):
        return "stale"
    return "landed"


Event = Literal["another landing", "a head moves", "a review is withdrawn", "the candidate's branch moves"]
EVENTS: Final[tuple[Event, ...]] = ("another landing", "a head moves", "a review is withdrawn", "the candidate's branch moves")


@dataclass(frozen=True)
class World:
    repo: Repo
    candidate: Candidate
    other: str                     # a change of somebody else, which merges cleanly
    newer: str                     # a later head of the last part


def make(root: Path, n: int = 3) -> World:
    """`main` one landing past the point where n changes started, all independent."""
    r = Repo(root)
    r.out("init", "-q", "-b", "main")

    def commit(parent: str | None, name: str) -> str:
        blob = subprocess.run(["git", "hash-object", "-w", "--stdin"], cwd=root, input=name, capture_output=True, text=True, check=True, env=IDENTITY).stdout.strip()
        r.out("read-tree", *(["--empty"] if parent is None else [parent]))
        r.out("update-index", "--add", "--cacheinfo", f"100644,{blob},{name}")
        return r.out("commit-tree", r.out("write-tree"), *([] if parent is None else ["-p", parent]), "-m", name)
    old = commit(None, "old")
    parts = tuple(Part(k + 1, commit(old, f"change-{k + 1}")) for k in range(n))
    base = r.merge(old, commit(old, "earlier"), "Merge pull request #90")
    r.out("update-ref", MAIN, base)
    return World(r, build(r, base, parts), commit(old, "other"), commit(parts[-1].head, "newer"))


def happen(w: World, what: Event) -> Callable[[Host], None]:
    def event(h: Host) -> None:
        last = w.candidate.parts[-1].pr
        if what == "another landing":
            main = h.repo.tip()
            h.repo.write(h.repo.merge(main, w.other, "Merge pull request #91"), main)
        elif what == "a head moves":
            h.heads[last] = w.newer
        elif what == "a review is withdrawn":
            h.withdrawn.add(last)
        else:
            h.branch = w.newer
    return event


def race(w: World, way: Way, what: Event | None, at: Point = "before the last look") -> tuple[Outcome, Host]:
    """One landing on `main` reset to the base, with `what` happening at `at`."""
    c = w.candidate
    w.repo.out("update-ref", MAIN, c.base)
    foreign: set[str] = set()
    h = Host(w.repo, way.rules, {p.pr: p.head for p in c.parts}, c.tip)
    if what is not None:
        event = happen(w, what)

        def watched(x: Host) -> None:
            before = x.repo.tip()
            event(x)
            if x.repo.tip() == before:
                return
            foreign.add(x.repo.tip())
        h.events = {at: watched}
    mine: list[str] = []
    write = Repo.write

    @dataclass(frozen=True)
    class Watched(Repo):
        def write(self, new: str, expected: str) -> None:
            write(self, new, expected)
            mine.append(new)
    h.repo = Watched(w.repo.path)
    try:
        way.land(h, c)
    except Refused:
        pass
    assert all(h.repo.reaches(h.repo.tip(), f) for f in foreign), "another landing was overwritten"
    return judge(h, c, tuple(t for t in mine if t not in foreign)), h


# ---------------------------------------------------------------------------------------------------------------
# What may be reported.

@dataclass(frozen=True)
class Shown:
    """What GitHub shows of a change."""
    head: str
    merged: bool
    open: bool


@dataclass(frozen=True)
class Report:
    landed: tuple[int, ...]        # may be reported as merged, by this landing
    waiting: tuple[int, ...]       # it is in main, and GitHub doesn't say so yet
    look: tuple[str, ...]          # for a person


def reconcile(r: Repo, c: Candidate, landing: str | None, shown: Mapping[int, Shown]) -> Report:
    """`landing`: the commit of `main` that brought the tip, found by reading `main`, never from the answer to a request. A change is
    reported only if its recorded head is in that commit and GitHub calls it merged. A closed change is no evidence of anything."""
    if landing is None:
        return Report((), (), ())
    if landing != c.tip and r.parents(landing) != (c.base, c.tip) or r.tree(landing) != c.tree:
        return Report((), (), (f"incident: {landing[:10]} isn't the tested batch on its base",))
    landed, waiting, look = [], [], []
    for p in c.parts:
        assert r.reaches(landing, p.head)
        s = shown[p.pr]
        if s.head != p.head:
            look.append(f"#{p.pr}: {p.head[:10]} landed, and its branch has moved on to {s.head[:10]}")
        elif s.merged:
            landed.append(p.pr)
        elif s.open:
            waiting.append(p.pr)
        else:
            look.append(f"#{p.pr}: in main, but closed and not marked as merged")
    return Report(tuple(landed), tuple(waiting), tuple(look))


def landing_of(r: Repo, c: Candidate) -> str | None:
    """The commit by which `main` took the candidate, or None. After a lost answer this is asked before anything is tried again."""
    main = r.tip()
    if not r.reaches(main, c.tip):
        return None
    for commit in r.out("rev-list", "--first-parent", "--reverse", f"{c.base}..{main}").splitlines():
        if r.reaches(commit, c.tip):
            return commit
    raise AssertionError("the tip is in main, but by no commit after the base")


def main() -> int:
    with tempfile.TemporaryDirectory() as d:
        w = make(Path(d))
        print("| Path | Event | " + " | ".join(POINTS) + " |\n|---|---|" + "---|" * len(POINTS))
        for way in PATHS:
            for what in EVENTS:
                print(f"| {way.name} | {what} | " + " | ".join(race(w, way, what, p)[0] for p in POINTS) + " |")
    return 0


if __name__ == "__main__":
    sys.exit(main())
