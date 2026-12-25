#!/usr/bin/env python3
"""Step I34: a stand-in for GitHub and a clock of its own, so that the integrator's own code can be run on a queue of any length.

`World` makes a queue of pull requests in local git repositories. `Bench` loads scripts/integrate.py from a directory, unchanged, and
replaces what it touches the outside with: `gh` (answered from the world), the time, sleeping, and the few reads that don't depend on
the queue's length. Git runs for real, on the local repositories. **Every call is counted under the part of the program that made it**,
and moves the clock by what `Costs` says; so the counts don't depend on the costs. Nothing here can reach GitHub.
"""
from __future__ import annotations

import importlib
import json
import os
import re
import subprocess
import sys
import tempfile
from collections import Counter
from collections.abc import Callable, Iterator
from contextlib import contextmanager
from dataclasses import dataclass, field
from datetime import datetime, timedelta, timezone
from pathlib import Path
from types import ModuleType, SimpleNamespace
from typing import Any, Final, Literal, Self

START: Final = datetime(2026, 12, 24, 12, tzinfo=timezone.utc)
REPO: Final = "o/r"

# What an entry of the queue is, as the queue would find it if it asked everything anew.
State = Literal["ready",        # green, reviewed, and recorded as ready
                "running",      # its checks still run
                "conflict",     # ready, but it conflicts with main in a document: blocked
                "lists",        # ready, and it conflicts with main in a generated Lean file only: not blocked
                "refused",      # recorded as ready, but the review has a finding since
                "overtaken"]    # ready, and one change went before it already
Part = Literal["discovery", "record", "confirm", "conflict", "write", "landing"]
Call = Literal["api", "fetch", "merge-tree", "git", "inventory"]
LIST: Final = "Audit/Generated.lean"


@dataclass(frozen=True)
class Costs:
    """Seconds for one call. The report says where the values used come from."""
    api: float
    fetch: float
    merge_tree: float
    git: float
    inventory: float                             # to build and ask the inventory of a fresh checkout of main

    def of(self, call: Call) -> float:
        return {"api": self.api, "fetch": self.fetch, "merge-tree": self.merge_tree, "git": self.git, "inventory": self.inventory}[call]


@dataclass(frozen=True)
class Entry:
    pr: int
    state: State


# The bytes of real answers, sampled on 24 December: (fixed, for each item of a list). Counted apart from the time.
SIZES: Final[dict[str, tuple[int, int]]] = {"open": (2, 18018), "main": (43586, 0), "pull": (19895, 0), "commits": (2, 6696), "comments": (2, 10320),
                                           "reviews": (2, 3000), "events": (2, 1300), "files": (2, 9000), "checks": (40, 3000), "compare": (59647, 0), "commit": (43586, 0),
                                           "runs": (40, 14000), "write": (4000, 0), "stub": (0, 0)}


def run(cwd: str, *args: str) -> str:
    env = {**os.environ, **{f"GIT_{r}_{k}": v for r in ("AUTHOR", "COMMITTER") for k, v in (("NAME", "t"), ("EMAIL", "t@example.invalid"))}}
    return subprocess.run(["git", *args], cwd=cwd, env=env, check=True, capture_output=True, text=True).stdout.strip()


def iso(t: datetime) -> str:
    return t.strftime("%Y-%m-%dT%H:%M:%SZ")


@dataclass
class World:
    """`origin` (bare) and `clone` under `root`. The entries are given oldest first."""
    root: str
    entries: tuple[Entry, ...]
    record: ModuleType                           # scripts/integration_record.py
    now: datetime = START
    ci: float = 420.0                            # seconds that the checks of a refreshed head take
    heads: dict[int, str] = field(default_factory=dict)
    green: dict[str, datetime] = field(default_factory=dict)      # head → when its checks end
    closed: set[int] = field(default_factory=set)
    comments: dict[int, dict[str, Any]] = field(default_factory=dict)       # the record's comment of a change
    calls: Counter[tuple[str, str]] = field(default_factory=Counter)        # (part, call)
    bytes: Counter[str] = field(default_factory=Counter)                    # part → bytes read
    marks: dict[str, datetime] = field(default_factory=dict)

    @property
    def origin(self) -> str:
        return str(Path(self.root, "origin"))

    @property
    def clone(self) -> str:
        return str(Path(self.root, "clone"))

    def build(self) -> Self:
        work = str(Path(self.root, "work"))
        run(self.root, "init", "-q", "--bare", "-b", "main", self.origin)
        run(self.root, "clone", "-q", self.origin, work)
        Path(work, "doc").mkdir()
        Path(work, "Cleap").mkdir()
        shared = Path(work, "doc/shared.md")
        shared.write_text("old\n")
        Path(work, "Audit").mkdir()
        lists = Path(work, LIST)
        lists.write_text("-- old\n")
        run(work, "add", "-A")
        run(work, "commit", "-qm", "base")
        run(work, "branch", "-M", "main")
        base = run(work, "rev-parse", "HEAD")
        shared.write_text("main's\n")
        lists.write_text("-- main's\n")
        run(work, "commit", "-qam", "main moved")
        run(work, "push", "-q", "origin", "main")
        for i, e in enumerate(self.entries):
            run(work, "checkout", "-q", "--detach", base)
            Path(work, "Cleap").mkdir(exist_ok=True)
            Path(work, f"Cleap/X{e.pr}.lean").write_text(f"-- {e.pr}\n")
            if e.state == "conflict":
                shared.write_text("the change's\n")
            if e.state == "lists":
                lists.write_text(f"-- {e.pr}\n")
            run(work, "add", "-A")
            run(work, "commit", "-qm", f"change {e.pr}")
            self.heads[e.pr] = head = run(work, "rev-parse", "HEAD")
            at = self.ready_at(i)
            self.green[head] = START + timedelta(days=1) if e.state == "running" else at
            if e.state != "running":
                events: list[Any] = [self.record.Ready(at, at, head, head, "r", at, at, ("all green",), "same head")]
                if e.state == "overtaken":
                    events.append(self.record.Overtaken(at + timedelta(seconds=30), 9999, None))
                if e.state == "conflict":
                    events.append(self.record.Blocked(at, "a conflict with main"))
                self.comments[e.pr] = {"id": 10 * e.pr, "body": self.record.render(events)}
        if self.entries:
            run(work, "push", "-q", "origin", *(f"{h}:refs/pull/{n}/head" for n, h in self.heads.items()))
        run(self.root, "clone", "-q", self.origin, self.clone)
        return self

    def ready_at(self, i: int) -> datetime:
        return START - timedelta(hours=3) + timedelta(minutes=i)

    def move_main(self) -> None:
        """Another change landed."""
        run(self.origin, "update-ref", "refs/heads/main", run(self.origin, "commit-tree", "main^{tree}", "-p", "main", "-m", "a landing"))

    def move_head(self, pr: int) -> None:
        """The change's thread pushed: a new commit, green and reviewed at once."""
        new = run(self.origin, "commit-tree", f"{self.heads[pr]}^{{tree}}", "-p", self.heads[pr], "-m", "a repair")
        run(self.origin, "update-ref", f"refs/pull/{pr}/head", new)
        self.heads[pr], self.green[new] = new, self.now

    # -- what the program sees

    def spend(self, part: Part, call: Call, costs: Costs) -> None:
        self.calls[part, call] += 1
        self.now += timedelta(seconds=costs.of(call))

    def pull(self, n: int) -> dict[str, Any]:
        head = self.heads[n]
        return {"number": n, "state": "closed" if n in self.closed else "open", "draft": False, "merged": n in self.closed, "mergeable": True, "changed_files": 1,
                "base": {"ref": "main"}, "head": {"sha": head, "ref": f"b{n}", "repo": {"full_name": REPO}}, "merge_commit_sha": run(self.origin, "rev-parse", "main")}

    def commit(self, sha: str) -> dict[str, Any]:
        tree, *parents = run(self.origin, "show", "-s", "--format=%T %P", sha).split()
        return {"sha": sha, "commit": {"tree": {"sha": tree}}, "parents": [{"sha": p} for p in parents]}

    def answer(self, args: list[str]) -> tuple[str, int, Any]:
        """(kind, items, answer) of one `gh api` call."""
        write = args[1] if args[0] == "-X" else None
        url = args[2] if write else args[0]
        path = url.removeprefix(f"repos/{REPO}/").split("?")[0]
        fields = dict(x.split("=", 1) for x in args if "=" in x and not x.startswith("repos/"))
        state = {e.pr: e.state for e in self.entries}
        if write == "PUT" and (m := re.fullmatch(r"pulls/(\d+)/update-branch", path)):
            n = int(m[1])
            assert fields["expected_head_sha"] == self.heads[n]
            tree = run(self.origin, "merge-tree", "--write-tree", self.heads[n], "main").splitlines()[0]
            new = run(self.origin, "commit-tree", tree, "-p", self.heads[n], "-p", "main", "-m", "refresh")
            run(self.origin, "update-ref", f"refs/pull/{n}/head", new)
            self.heads[n], self.green[new] = new, self.now + timedelta(seconds=self.ci)
            self.marks["refreshed"], self.marks["green"] = self.now, self.green[new]
            return "write", 1, {}
        if write == "PUT" and (m := re.fullmatch(r"pulls/(\d+)/merge", path)):
            n = int(m[1])
            assert fields["sha"] == self.heads[n] and self.green[self.heads[n]] <= self.now, "merged a head that isn't green"
            new = run(self.origin, "commit-tree", f"{self.heads[n]}^{{tree}}", "-p", "main", "-p", self.heads[n], "-m", "landing")
            run(self.origin, "update-ref", "refs/heads/main", new)
            self.closed.add(n)
            self.marks["merged"] = self.now
            return "write", 1, {"sha": new}
        if write == "POST" and (m := re.fullmatch(r"issues/(\d+)/comments", path)):
            self.comments[int(m[1])] = {"id": 10 * int(m[1]), "body": fields["body"]}
            return "write", 1, {"id": 10 * int(m[1])}
        if write == "PATCH" and (m := re.fullmatch(r"issues/comments/(\d+)", path)):
            self.comments[int(m[1]) // 10]["body"] = fields["body"]
            return "write", 1, {}
        assert write is None, args
        if path == "pulls":
            got = [self.pull(e.pr) for e in self.entries if e.pr not in self.closed]
            return "open", len(got), got
        if path == "commits/main":
            return "main", 1, {"sha": run(self.origin, "rev-parse", "main")}
        if m := re.fullmatch(r"commits/([0-9a-f]{40})", path):
            return "commit", 1, self.commit(m[1])
        if m := re.fullmatch(r"commits/([0-9a-f]{40})/check-runs", path):
            done = self.green[m[1]] <= self.now
            at = iso(self.green[m[1]])
            run_ = {"status": "completed" if done else "in_progress", "conclusion": "success" if done else None, "completed_at": at if done else None}
            return "checks", 13, {"check_runs": [{"name": "all green", **run_}]}
        if m := re.fullmatch(r"compare/([0-9a-f]{40})\.\.\.([0-9a-f]{40})", path):
            inside = subprocess.run(["git", "merge-base", "--is-ancestor", m[1], m[2]], cwd=self.origin, check=False).returncode == 0
            files = [{"filename": f} for f in run(self.origin, "diff", "--name-only", f"{m[1]}...{m[2]}").splitlines()]
            return "compare", 1, {"status": "ahead" if inside else "diverged", "files": files}
        if path == "actions/runs":
            return "runs", 1, {"workflow_runs": [{"name": "CI", "status": "completed"}]}
        m = re.fullmatch(r"(pulls|issues)/(\d+)(?:/(\w+))?", path)
        assert m is not None, args
        n = int(m[2])
        if m[3] is None:
            return "pull", 1, self.pull(n)
        if m[3] == "commits":
            shas = run(self.origin, "rev-list", "--reverse", "--first-parent", f"main..refs/pull/{n}/head").splitlines()
            return "commits", len(shas), [self.commit(s) for s in shas]
        if m[3] == "files":
            return "files", 1, [{"filename": f"Cleap/X{n}.lean"}]
        if m[3] == "events":
            return "events", 10, []
        reviewed = iso(START - timedelta(hours=4))
        if m[3] == "reviews":
            finding = {"user": {"login": "chatgpt-codex-connector[bot]"}, "submitted_at": iso(START - timedelta(minutes=1)), "commit_id": self.heads[n], "html_url": "u"}
            return "reviews", 1, [finding] if state[n] == "refused" else []
        assert m[3] == "comments", args
        got = [{"id": s, "author_association": "NONE", "user": {"login": "chatgpt-codex-connector[bot]"}, "created_at": reviewed, "html_url": "u",
                "body": f"codex-review-receipt Didn't find any major issues **Reviewed commit:** `{sha}`"}
               for s, sha in enumerate(run(self.origin, "rev-list", "--first-parent", f"refs/pull/{n}/head", "^main~1").splitlines())]
        if n in self.comments:
            got.append({**self.comments[n], "author_association": "OWNER", "user": {"login": "owner"}, "created_at": reviewed, "html_url": "u"})
        return "comments", len(got), got


class Bench:
    """The integrator's modules from `scripts`, tied to a world. One at a time: the modules are global."""

    def __init__(self, scripts: Path, world: Callable[[ModuleType], World], costs: Costs) -> None:
        for name in ("integrate", "integration_record", "main_checks", "change_routes"):
            sys.modules.pop(name, None)
        sys.path.insert(0, str(scripts))
        try:
            self.integrate: Any = importlib.import_module("integrate")
        finally:
            sys.path.remove(str(scripts))
        assert self.integrate.__file__ is not None and Path(self.integrate.__file__).resolve().parent == scripts.resolve()
        self.costs, self.parts = costs, ["landing"]
        self.world = world(self.integrate.record)
        self._tie()

    @contextmanager
    def part(self, name: Part) -> Iterator[None]:
        self.parts.append(name)
        try:
            yield
        finally:
            self.parts.pop()

    def spend(self, call: Call, kind: str = "stub", items: int = 0) -> None:
        part: Any = self.parts[-1]
        self.world.spend(part, call, self.costs)
        self.world.bytes[part] += SIZES[kind][0] + SIZES[kind][1] * items

    def _tie(self) -> None:
        w, i = self.world, self.integrate

        class Virtual(datetime):
            @classmethod
            def now(cls, tz: Any = None) -> Any:
                return w.now

        def gh(args: list[str]) -> Any:
            kind, items, got = w.answer(args)
            self.spend("api", kind, items)
            return json.loads(json.dumps(got))

        def process(args: list[str], **more: Any) -> Any:
            assert args[0] == "git", f"the program starts {args[:3]}"
            words = [a for a in args[1:] if not a.startswith("-") and a != i.EMPTY_TREE]
            self.spend("fetch" if words[0] in ("fetch", "push") else "merge-tree" if words[0] == "merge-tree" else "git")
            return subprocess.run(args, **{**more, "cwd": more.get("cwd") or w.clone})

        def sleep(seconds: float) -> None:
            w.now += timedelta(seconds=seconds)

        def reads(n: int, answer: Any) -> Callable[..., Any]:
            """A read whose cost doesn't depend on the queue's length, or that would leave this process."""
            def f(*_: Any) -> Any:
                for _k in range(n):
                    self.spend("api")
                return answer
            return f
        i.gh, i.datetime, i.time = gh, Virtual, SimpleNamespace(sleep=sleep)
        i.subprocess = SimpleNamespace(run=process, CalledProcessError=subprocess.CalledProcessError)
        i.main_states, i.store_published, i.backstop_red = reads(3, []), reads(3, True), reads(3, None)
        step = [i.Step(k, 0.0) for k in range(1, 5)]

        def generated(_: Any, tree: str) -> frozenset[str]:
            self.spend("inventory")
            return frozenset({LIST})
        i.Tool.generated = generated
        i.compare_orders = lambda *_: i.Orders(*step)
        i.log = lambda *_: None
        for name, part in (("look", "discovery"), ("look_at", "record"), ("still_ready", "confirm"), ("blocker", "conflict"), ("save", "write")):
            self._wrap(i.Queue, name, part)

    def _wrap(self, cls: Any, name: str, part: Any) -> None:
        real = getattr(cls, name)

        def wrapped(*args: Any, **more: Any) -> Any:
            with self.part(part):
                return real(*args, **more)
        setattr(cls, name, wrapped)

    def queue(self, allowed: list[int], ahead: dict[int, str] | None = None) -> Any:
        q = self.integrate.Queue(REPO, ahead=ahead)
        q.left, q.by_age = list(allowed), True
        return q


@contextmanager
def bench(scripts: Path, entries: tuple[Entry, ...], costs: Costs, ci: float = 420.0) -> Iterator[Bench]:
    with tempfile.TemporaryDirectory(prefix="i34-") as root:
        yield Bench(scripts, lambda record: World(root, entries, record, ci=ci).build(), costs)
