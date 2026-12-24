#!/usr/bin/env python3
"""Tests of the model in pair.py, on disposable local repositories. No network, no Lean, no Agda. Usage:

    scripts/i27/test_pair.py        prints one line for each test; exit 1 at the first failure
"""
from __future__ import annotations

import functools
import itertools
import json
import os
import shutil
import subprocess
import sys
import tempfile
from collections.abc import Callable
from dataclasses import dataclass, field, replace
from pathlib import Path
from typing import Final

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
sys.path.insert(0, str(Path(__file__).resolve().parent))
import change_routes   # noqa: E402
import integrate       # noqa: E402
import pair            # noqa: E402
from pair import Apart, Binding, Change, Check, Journal, Land, Now, Review, Stop, Wait   # noqa: E402

ROOT: Final = Path(__file__).resolve().parents[2]
LEAN_PR, AGDA_PR, CANDIDATE = 1, 2, 3
CONCLUSIONS: Final = ("failure", "cancelled", "skipped", "neutral", "timed_out", "action_required", "stale")


def git(cwd: str, *args: str) -> str:
    return integrate.git(*args, cwd=cwd, env=pair.IDENTITY)


def commit(cwd: str, parent: str | None, files: dict[str, str | None], message: str = "x") -> str:
    """A commit on `parent` with these files written (None: deleted); no branch moves."""
    if parent is not None:
        git(cwd, "checkout", "-q", "--detach", parent)
    for p, text in files.items():
        f = Path(cwd, p)
        if text is None:
            f.unlink()
        else:
            f.parent.mkdir(parents=True, exist_ok=True)
            f.write_text(text)
    git(cwd, "add", "-A")
    git(cwd, "commit", "-q", "-m", message)
    return git(cwd, "rev-parse", "HEAD")


@dataclass(frozen=True)
class World:
    """A repository with this tree's own workflow and policy, one Lean and one Agda change on an older base, and `main`
    a landing further on, so that both changes are behind."""
    path: str
    base: str
    lean: Change
    agda: Change
    binding: Binding


def make_world(path: str) -> World:
    Path(path).mkdir()
    git(path, "init", "-q", "-b", "main")
    git(path, "config", "commit.gpgsign", "false")
    real = {p: (ROOT / p).read_text() for p in (pair.CI, "scripts/change_routes.py", "agda/scripts/check.sh")}
    old = commit(path, None, {**real, "Cleap/A.lean": "a\n", "agda/src/A.agda": "a\n", "lakefile.toml": "x\n", "doc/D.md": "d\n"})
    lean = commit(path, old, {"Cleap/L.lean": "l\n", "doc/reports/REPORT-L.md": "l\n"})
    agda = commit(path, old, {"agda/clients/G.agda": "g\n", "doc/reports/REPORT-G.md": "g\n"})
    base = commit(path, old, {"Cleap/B.lean": "b\n", "agda/src/B.agda": "b\n"})
    git(path, "update-ref", "refs/heads/main", base)
    a, b = (Change(n, h, frozenset(git(path, "diff", "--no-renames", "--name-only", old, h).splitlines()),
                   Review(h, True, f"receipt {n}"), True) for n, h in ((LEAN_PR, lean), (AGDA_PR, agda)))
    ok = pair.eligible(a, b, base_red=None, front=LEAN_PR)
    assert isinstance(ok, pair.Eligible), ok
    tip = pair.build(base, a, b, cwd=path)
    assert isinstance(tip, str)
    return World(path, base, a, b, pair.bind(base, ok, tip, cwd=path))


# What git says of commits never changes, so each question is asked once.

@functools.lru_cache(maxsize=None)
def reaches(path: str, main: str, head: str) -> bool:
    return subprocess.run(["git", "merge-base", "--is-ancestor", head, main], cwd=path).returncode == 0


@functools.lru_cache(maxsize=None)
def first_parents(path: str, main: str) -> tuple[tuple[str, ...], ...]:
    return tuple(tuple(l.split()) for l in git(path, "log", "--first-parent", "--format=%H %T %P", main).splitlines())


@functools.lru_cache(maxsize=None)
def merged_into(path: str, main: str, tip: str) -> str:
    new = pair.merge_commit(main, tip, f"Merge pull request #{CANDIDATE}", path)
    assert isinstance(new, str)
    return new


class Crash(Exception):
    pass


@dataclass
class FakeHub:
    """GitHub, as far as the model uses it, on a local repository. It outlives a crash of the integrator. `crash_at`: the
    n-th effect from now raises, before (even n) or after (odd n) it happened."""
    w: World
    heads: dict[int, str]
    reviews: dict[int, Review | None]
    willing: dict[int, bool] = field(default_factory=lambda: {LEAN_PR: True, AGDA_PR: True})
    is_merged: set[int] = field(default_factory=set)
    red: str | None = None
    branch: str | None = None
    opened: int = 0
    finding: bool = False
    checks: tuple[Check, ...] = ()
    run_over: bool = False
    slow_mark: int = 0                                      # looks before the host marks the two changes merged
    before_merge: Callable[["FakeHub"], None] | None = None  # what happens between the last look and the merge
    crash_at: int | None = None
    calls: int = 0
    merges: int = 0
    main: str = ""

    def __post_init__(self) -> None:
        self.main = self.w.base

    def effect(self, act: Callable[[], None]) -> None:
        n, self.calls = self.calls, self.calls + 1
        if self.crash_at == 2 * n:
            raise Crash
        act()
        if self.crash_at == 2 * n + 1:
            raise Crash

    def move_main(self, new: str) -> None:
        assert reaches(self.w.path, new, self.main), "a protected main only grows"
        self.main = new
        for n, h in self.heads.items():    # GitHub: a change whose head `main` reaches is merged
            if reaches(self.w.path, new, h):
                self.is_merged.add(n)

    def look(self, b: Binding) -> Now:
        return Now(self.main, self.red, (self.heads[LEAN_PR], self.heads[AGDA_PR]), (self.reviews[LEAN_PR], self.reviews[AGDA_PR]),
                   (self.willing[LEAN_PR], self.willing[AGDA_PR]), self.branch, self.finding, self.checks, self.run_over)

    def publish(self, b: Binding) -> None:
        def act() -> None:
            if self.branch is None:
                self.branch, self.opened = b.tip, self.opened + 1
        self.effect(act)

    def merge(self, b: Binding) -> None:
        def act() -> None:
            if CANDIDATE in self.is_merged:
                return                       # a second delivery of the request
            if self.before_merge is not None:
                self.before_merge(self)
            assert self.branch == b.tip, "GitHub refuses: the head isn't the pinned one"
            self.is_merged.add(CANDIDATE)
            self.merges += 1
            self.move_main(merged_into(self.w.path, self.main, b.tip))
        self.effect(act)

    def landing_of(self, tip: str) -> tuple[str, tuple[str, ...], str] | None:
        for sha, tree, *parents in first_parents(self.w.path, self.main):
            if len(parents) == 2 and parents[1] == tip:
                return sha, tuple(parents), tree
        return None

    def merged(self, pr: int) -> bool:
        if self.slow_mark > 0:
            self.slow_mark -= 1
            return False
        return pr in self.is_merged

    def withdraw(self, b: Binding) -> None:
        def act() -> None:
            self.branch = None
        self.effect(act)

    # what CI does

    def ci(self, conclusion: dict[str, str | None] | None = None, over: bool = True, run: int = 7) -> None:
        b = self.w.binding
        c: dict[str, str | None] = {n: "success" for n in b.required}
        self.checks += tuple(Check(n, v, run, 1, b.tip, b.tree) for n, v in (c | (conclusion or {})).items())
        self.run_over = over


def hub_of(w: World) -> FakeHub:
    return FakeHub(w, {LEAN_PR: w.lean.head, AGDA_PR: w.agda.head}, {LEAN_PR: w.lean.review, AGDA_PR: w.agda.review})


def journal_of(w: World) -> Journal:
    j = Journal()
    j.begin(w.binding)
    return j


def settle(hub: FakeHub, j: Journal, events: dict[int, Callable[[FakeHub], None]], limit: int = 12) -> None:
    """Steps until the end or the limit; `events[k]` happens before step k. A crash is a restart with the same journal."""
    for k in range(limit):
        if k in events:
            events[k](hub)
        try:
            pair.advance(hub, j)
        except Crash:
            hub.crash_at = None
        invariant(hub, j)
        if j.end is not None and j.cleared and k >= max(events, default=0):
            return


def invariant(hub: FakeHub, j: Journal) -> None:
    """`main` holds neither change or both, and what it holds of them is one merge."""
    in_main = {n for n in (LEAN_PR, AGDA_PR) if n in hub.is_merged}
    assert in_main in (set(), {LEAN_PR, AGDA_PR}), "one change landed without the other"
    assert hub.merges <= 1 and hub.opened <= 1
    if j.end is not None and j.end[0] == "landed":
        done = hub.landing_of(hub.w.binding.tip)
        assert done is not None and done[1] == (hub.w.base, hub.w.binding.tip) and done[2] == hub.w.binding.tree
        assert len(in_main) == 2


# ---------------------------------------------------------------------------------------------------------------

def test_eligibility(w: World) -> None:
    ok = pair.eligible(w.agda, w.lean, base_red=None, front=AGDA_PR)
    assert ok == pair.Eligible(w.lean, w.agda), "the order of the arguments must not matter"

    def refused(want: str, a: Change = w.lean, b: Change = w.agda, **kw: object) -> None:
        got = pair.eligible(a, b, **{"base_red": None, "front": a.pr, **kw})   # type: ignore[arg-type]
        assert isinstance(got, pair.Refused) and any(want in y for y in got.why), (want, got)

    def files(c: Change, *more: str) -> Change:
        return replace(c, files=c.files | frozenset(more))

    refused("not one Lean and one Agda", b=replace(w.lean, pr=9))
    refused("not one Lean and one Agda", b=replace(w.agda, files=frozenset({"doc/X.md"})))
    refused("not one Lean and one Agda", a=files(w.lean, "agda/src/Z.agda"))
    refused("main is red", base_red="a landing")
    refused("it is the turn of #7", front=7)
    refused("a second overtake of #8", overtaken=frozenset({8}))
    refused("a conflict in", conflicted=frozenset({"doc/D.md"}))
    # After a dropped candidate each change is tested alone (B7): no partner, the old one or another.
    refused(f"#{LEAN_PR}: was in a pair that was dropped", tried=(w.binding,))
    refused(f"#{LEAN_PR}: was in a pair that was dropped", b=replace(w.agda, pr=9, head="f" * 40, review=Review("f" * 40, True, "")), tried=(w.binding,))
    refused(f"#{AGDA_PR}: was in a pair that was dropped", a=replace(w.lean, pr=9, head="f" * 40, review=Review("f" * 40, True, "")), tried=(w.binding,))
    refused("no clean review", a=replace(w.lean, review=None))
    refused("no clean review", b=replace(w.agda, review=Review(w.agda.head, False, "")))
    # A clean review of another commit is none, unless only clean refreshes lie between.
    older = replace(w.lean, review=Review("e" * 40, True, ""))
    refused("no clean review", a=older)
    assert isinstance(pair.eligible(replace(older, same_change=frozenset({"e" * 40})), w.agda, base_red=None, front=1), pair.Eligible)
    refused("own checks aren't green", b=replace(w.agda, own_checks_green=False))
    refused("on hold", a=replace(w.lean, authorised=False))
    refused("a draft", a=replace(w.lean, draft=True))
    refused("blocked by PR 7", b=replace(w.agda, blocked="PR 7"))
    refused("dependencies are unknown", a=replace(w.lean, rebuilds=None))
    refused("near the root", a=replace(w.lean, rebuilds=frozenset(map(str, range(integrate.NEAR_ROOT)))))
    refused("both touch doc/STREAMS.md", a=files(w.lean, "doc/STREAMS.md"), b=files(w.agda, "doc/STREAMS.md"))
    for path, want in ((".github/workflows/ci.yml", "shared path"), ("scripts/integrate.py", "shared path"), ("flake.nix", "unknown path"),
                       ("scripts/check-trace.sh", "workflow"), ("scripts/checks.d/200-X.sh", "workflow"), ("scripts/x/measure.py", "workflow"),
                       ("scripts/fixtures/x.json", "data of the checks"), ("lean-toolchain", "toolchain"), ("lakefile.toml", "toolchain"),
                       ("Audit/Library.lean", "audit"), ("Cleap/Meta/AuditChecks.lean", "audit")):
        refused(want, a=files(w.lean, path))
    for path in ("agda/scripts/check.sh", "agda/toolchain.nix", "agda/cleap-agda.agda-lib", "agda/clients/X/x.agda-lib", "agda/expected/a.txt",
                 "agda/clients/expected.txt", "agda/clients/search.txt", "agda/clients/main/table.txt"):
        refused("Agda check", b=files(w.agda, path))
    for path in ("agda/x9/x9.agda-lib", "agda/x9/expected.txt", "agda/clients/X/M.agda", "agda/test/refused/X/M.agda"):
        assert isinstance(pair.eligible(w.lean, files(w.agda, path), base_red=None, front=1), pair.Eligible), path
    # The proposed rule: a directory of the change's own, and only that.
    mine = files(w.lean, "scripts/x/measure.py")
    assert isinstance(pair.eligible(mine, w.agda, base_red=None, front=1, rules=pair.PROPOSED, own=frozenset({"scripts/x/"})), pair.Eligible)
    refused("workflow", a=mine, rules=pair.PROPOSED)
    refused("workflow", a=files(mine, "scripts/new.py"), rules=pair.PROPOSED, own=frozenset({"scripts/x/"}))


def test_own_directories(w: World) -> None:
    def own(files: dict[str, str | None], base: str = w.base) -> frozenset[str]:
        tip = commit(w.path, base, files)
        return pair.own_directories(base, tip, git(w.path, "diff", "--name-only", base, tip).splitlines(), cwd=w.path)
    new: dict[str, str | None] = {"scripts/x9/run.py": "print()\n"}
    assert own(new) == {"scripts/x9/"}
    assert own({**new, "doc/a.md": "scripts/x9/run.py\n"}) == {"scripts/x9/"}
    for reader in (".github/workflows/other.yml", "scripts/check-y.sh", "agda/scripts/more.sh", "lakefile.toml", "scripts/tool"):
        assert own({**new, reader: "run scripts/x9/run.py\n"}) == frozenset(), reader
    assert own({**new, "scripts/check-y.sh": 'here=$(dirname "$0"); "$here"/x9/run.py\n'}) == frozenset()
    base = commit(w.path, w.base, new)
    assert own({"scripts/x9/run.py": "print(1)\n"}, base) == frozenset(), "a directory that was there before"


def test_conflict(w: World) -> None:
    a = commit(w.path, w.base, {"doc/D.md": "one\n"})
    b = commit(w.path, w.base, {"doc/D.md": "two\n"})
    assert pair.build(w.base, replace(w.lean, head=a), replace(w.agda, head=b), cwd=w.path) == frozenset({"doc/D.md"})


def test_binding(w: World) -> None:
    """The candidate is what it says, and is refused otherwise; the same inputs give the same commit."""
    again = pair.build(w.base, w.lean, w.agda, cwd=w.path)
    assert again == w.binding.tip
    good = pair.Eligible(w.lean, w.agda)

    def refused(tip: str, e: pair.Eligible = good) -> None:
        try:
            pair.bind(w.base, e, tip, cwd=w.path)
        except AssertionError:
            return
        raise SystemError("bound")
    refused(str(pair.build(w.base, w.agda, w.lean, cwd=w.path)))     # the other order
    extra = commit(w.path, w.binding.tip, {"Cleap/E.lean": "e\n"})
    refused(git(w.path, "commit-tree", f"{extra}^{{tree}}", "-p", f"{w.binding.tip}^1", "-p", w.agda.head, "-m", "x"))   # an edit
    # An edit of a path that a change touches anyway, in the last merge or in the one before it.
    first = git(w.path, "rev-parse", f"{w.binding.tip}^1")

    def edited(merge: str, second: str, onto: str) -> str:
        tree = git(w.path, "rev-parse", commit(w.path, merge, {"Cleap/L.lean": "edited\n"}) + "^{tree}")
        return git(w.path, "commit-tree", tree, "-p", onto, "-p", second, "-m", "x")
    refused(edited(w.binding.tip, w.agda.head, first))
    refused(git(w.path, "commit-tree", w.binding.tree, "-p", edited(first, w.lean.head, w.base), "-p", w.agda.head, "-m", "x"))
    refused(w.binding.tip, pair.Eligible(replace(w.lean, review=None), w.agda))
    refused(w.binding.tip, pair.Eligible(w.lean, replace(w.agda, review=Review("e" * 40, True, ""))))


def test_both_suites(w: World) -> None:
    """In a checkout of GitHub's test merge of the candidate, the workflow's own policy asks for both suites, and its verdict
    is green only when every job of both has succeeded. The same after the landing, for `main`'s run."""
    b = w.binding
    merge = pair.merge_commit(w.base, b.tip, "test merge", w.path)
    assert isinstance(merge, str) and git(w.path, "rev-parse", f"{merge}^{{tree}}") == b.tree, "CI would test another tree"
    git(w.path, "checkout", "-q", "--detach", merge)
    script = [sys.executable, "scripts/change_routes.py"]
    for event, more in (("pull_request", []), ("push", ["--before", w.base])):
        out = subprocess.run([*script, "changes", "--event", event, *more], cwd=w.path, capture_output=True, text=True, check=True)
        assert out.stdout.split() == ["lean=true", "agda=true"], out.stdout
    one = subprocess.run([*script, "changes", "--event", "push", "--before", f"{b.tip}^1"], cwd=w.path, capture_output=True, text=True, check=True)
    assert one.stdout.split() == ["lean=true", "agda=true"], "a push of several commits needs everything"
    jobs = change_routes.ALWAYS + change_routes.LEAN_JOBS + change_routes.AGDA_JOBS
    needs = {j: {"result": "success", "outputs": {"lean": "true", "agda": "true"} if j == "changes" else {}} for j in jobs}

    def says(n: object) -> int:
        return subprocess.run([*script, "verdict"], cwd=w.path, capture_output=True, env={**os.environ, "NEEDS": json.dumps(n)}).returncode
    assert says(needs) == 0
    for j in jobs:
        for bad in ("skipped", "cancelled", "failure"):
            assert says({**needs, j: {**needs[j], "result": bad}}) == 1, (j, bad)


def test_required_checks(_: World) -> None:
    """The names are those of a real run in which both suites ran, and a workflow of another shape is refused."""
    ci = (ROOT / pair.CI).read_text()
    want = pair.required_checks(ci)
    snapshot = json.loads((Path(__file__).with_name("round-3.17.json")).read_text())
    for run in snapshot["mixed_runs"]:
        assert want == {j["name"] for j in run["jobs"]} and {j["conclusion"] for j in run["jobs"]} == {"success"}, run["id"]
    for bad in (ci.replace("        part: [a, b, c]\n", "        part: [a, b, c]\n        os: [x]\n"),
                ci.replace("\n  scripts:\n", "\n  scripts:\n    runs-on: x\n  another:\n", 1)):
        assert bad != ci
        try:
            pair.required_checks(bad)
        except ValueError:
            continue
        raise AssertionError("a workflow of another shape was read")


def test_decision(w: World) -> None:
    """Every combination of the conditions of `decide`: a landing exactly when all are met."""
    b = w.binding
    good = tuple(Check(n, "success", 7, 1, b.tip, b.tree) for n in sorted(b.required))
    other = Review(b.lean.head, True, "another receipt")
    dims: tuple[tuple[dict[str, object], ...], ...] = (
        ({"main": b.base}, {"main": "f" * 40}), ({"main_red": None}, {"main_red": "x"}),
        ({"heads": (b.lean.head, b.agda.head)}, {"heads": ("f" * 40, b.agda.head)}, {"heads": (b.lean.head, "f" * 40)}),
        ({"reviews": (b.lean.review, b.agda.review)}, {"reviews": (other, b.agda.review)}, {"reviews": (b.lean.review, None)}),
        ({"willing": (True, True)}, {"willing": (False, True)}, {"willing": (True, False)}),
        ({"tip": b.tip}, {"tip": None}, {"tip": "f" * 40}), ({"finding": False}, {"finding": True}),
        ({"checks": good}, {"checks": good[1:]}, {"checks": ()}), ({"run_over": True}, {"run_over": False}))
    count = 0
    for choice in itertools.product(*(range(len(d)) for d in dims)):
        fields: dict[str, object] = {}
        for d, i in zip(dims, choice):
            fields |= d[i]
        act = pair.decide(b, Now(**fields))   # type: ignore[arg-type]
        assert isinstance(act, Land) == (not any(choice)), (choice, act)
        count += 1
    print(f"    ({count} combinations)")


def test_evidence(w: World) -> None:
    """Each required check in turn: missing, not completed, or with any conclusion but success."""
    b = w.binding
    good = [Check(n, "success", 7, 1, b.tip, b.tree) for n in sorted(b.required)]
    assert pair.verdict(b, good, True) is None and isinstance(pair.verdict(b, good, False), Wait)
    for i, c in enumerate(good):
        rest = good[:i] + good[i + 1:]
        for bad in CONCLUSIONS:
            for over in (True, False):
                assert isinstance(pair.verdict(b, [*rest, replace(c, conclusion=bad)], over), Apart), (c.name, bad)
        assert isinstance(pair.verdict(b, rest, True), Apart) and isinstance(pair.verdict(b, rest, False), Wait)
        assert isinstance(pair.verdict(b, [*rest, replace(c, conclusion=None)], False), Wait)
        # Evidence about another tip, or the same tip merged with another main, is none.
        for foreign in (replace(c, head=b.lean.head), replace(c, tree="f" * 40)):
            assert isinstance(pair.verdict(b, [*rest, foreign], True), Apart)
        failed = replace(c, conclusion="failure")
        assert pair.verdict(b, [*rest, failed, replace(c, attempt=2)], True) is None           # run again in the same run
        assert isinstance(pair.verdict(b, [*rest, c, replace(failed, attempt=2)], True), Apart)
        assert isinstance(pair.verdict(b, [*good, replace(failed, run=8)], True), Apart)       # another run disagrees
        assert pair.verdict(b, [*good, c, c], True) is None                                    # delivered three times
    assert isinstance(pair.verdict(b, [*good, Check("memo-equal", "failure", 9, 1, b.tip, b.tree)], True), Apart)


def green(hub: FakeHub) -> None:
    hub.ci()


def test_lands(w: World) -> None:
    hub, j = hub_of(w), journal_of(w)
    hub.slow_mark = 2
    settle(hub, j, {1: lambda h: h.ci({"build": None}, over=False), 3: green})
    assert j.end is not None and j.end[0] == "landed" and hub.is_merged == {1, 2, 3} and hub.branch is None
    main = hub.main
    for _ in range(3):       # the same events delivered again
        assert pair.advance(hub, j) == j.end
        hub.merge(w.binding)
    assert hub.main == main and hub.merges == 1
    subjects = git(w.path, "log", "-3", "--topo-order", "--merges", "--format=%s", hub.main).splitlines()
    assert subjects == [f"Merge pull request #{n}" for n in (CANDIDATE, AGDA_PR, LEAN_PR)], subjects      # attribution


def moves(w: World) -> dict[str, Callable[[FakeHub], None]]:
    """What can change under a candidate."""
    new_main = commit(w.path, w.base, {"doc/N.md": "n\n"})
    new_head = commit(w.path, w.lean.head, {"Cleap/L.lean": "l2\n"})
    new_agda = commit(w.path, w.agda.head, {"agda/clients/G.agda": "g2\n"})

    def set_(name: str, value: object) -> Callable[[FakeHub], None]:
        return lambda h: setattr(h, name, value)
    return {"main moves": lambda h: h.move_main(new_main) if not h.merges else None,
            "the Lean head moves": lambda h: h.heads.update({LEAN_PR: new_head}),
            "the Agda head moves": lambda h: h.heads.update({AGDA_PR: new_agda}),
            "a finding on one change": lambda h: h.reviews.update({AGDA_PR: Review(w.agda.head, False, "finding")}),
            "a review withdrawn": lambda h: h.reviews.update({LEAN_PR: None}),
            "a hold": lambda h: h.willing.update({LEAN_PR: False}),
            "a finding on the candidate": set_("finding", True),
            "main turns red": set_("red", "a landing")}


def test_movement(w: World) -> None:
    """Each change of the world before each step, with a crash at each effect or none: it lands only if the change came
    after the merge, and `main` never holds one of the two alone."""
    count = landed = 0
    for name, move in moves(w).items():
        for when in range(5):
            for crash in (None, *range(8)):
                hub, j = hub_of(w), journal_of(w)
                hub.crash_at = crash
                merged_first: list[bool] = []

                def happen(h: FakeHub, move: Callable[[FakeHub], None] = move, seen: list[bool] = merged_first) -> None:
                    seen.append(h.merges == 1)
                    move(h)
                events: dict[int, Callable[[FakeHub], None]] = {}
                if when == 2:
                    events[2] = lambda h, happen=happen: (green(h), happen(h))[0]   # type: ignore[misc,func-returns-value]
                else:
                    events = {2: green, when: happen}
                settle(hub, j, events)
                assert j.end is not None, (name, when, crash)
                assert (j.end[0] == "landed") == merged_first[0], (name, when, crash, j.end)
                assert not (j.end[0] == "landed") or hub.is_merged >= {1, 2, 3}
                count, landed = count + 1, landed + (j.end[0] == "landed")
    assert 0 < landed < count
    print(f"    ({count} runs, {landed} of them landed before the change)")


def test_interval(w: World) -> None:
    """GitHub's merge isn't conditional on `main`. If `main` moves between the last look and the merge, the pair lands on
    a tree that nobody tested: the model can't prevent it, and says so. It is never reported as a success."""
    hub, j = hub_of(w), journal_of(w)
    new_main = commit(w.path, w.base, {"doc/N.md": "n\n"})
    hub.before_merge = lambda h: h.move_main(new_main)
    settle(hub, j, {1: green})
    assert j.end is not None and j.end[0] == "stopped" and "incident" in j.end[1], j.end


def test_abandoned(w: World) -> None:
    """A crash just before or after the withdrawal, and then every check green on a second attempt, or the finding gone,
    before the restart: the journal holds the decision, so the candidate is neither published nor landed again."""
    def second_attempt(h: FakeHub) -> None:
        h.checks = tuple(replace(c, conclusion="success", attempt=2) for c in h.checks)
    def finding(h: FakeHub) -> None:
        h.ci()
        h.finding = True

    def resolved(h: FakeHub) -> None:
        h.finding = False

    def red(h: FakeHub) -> None:
        h.ci({"build": "failure"})
    for crash in (2, 3):        # the second effect is the withdrawal
        for spoil, mend in ((red, second_attempt), (finding, resolved)):
            hub, j = hub_of(w), journal_of(w)
            assert pair.advance(hub, j) is None and hub.branch == w.binding.tip
            spoil(hub)
            hub.crash_at = crash
            assert pair.advance(hub, j) is None and j.end is not None and j.end[0] == "apart" and not j.cleared
            try:
                pair.advance(hub, j)
            except Crash:
                hub.crash_at = None
            else:
                raise SystemError("no crash")
            assert (hub.branch is None) == (crash == 3)
            try:
                j.begin(replace(w.binding, tip="f" * 40))
            except AssertionError:
                pass
            else:
                raise SystemError("another candidate was begun before this one was withdrawn")
            mend(hub)
            for _ in range(3):
                assert pair.advance(hub, j) == j.end
            assert j.cleared and hub.branch is None and hub.opened == 1 and not hub.merges and hub.main == w.base


def test_failure(w: World) -> None:
    """A red candidate is dropped for good, and each change needs a run of its own again."""
    for bad in ({"build": "failure"}, {"agda (modules)": "failure"}, {"audit": "cancelled"}, {"self-test (a)": "skipped"}):
        for crash in (None, *range(6)):
            hub, j = hub_of(w), journal_of(w)
            hub.crash_at = crash
            settle(hub, j, {1: lambda h, bad=bad: h.ci({**bad, "all green": "failure"})})   # type: ignore[misc]
            assert j.end is not None and j.end[0] == "apart" and hub.main == w.base and not hub.is_merged and hub.branch is None
            hub.checks = ()
            hub.ci()                          # green at last: too late
            assert pair.advance(hub, j) == j.end and hub.main == w.base
            try:
                j.begin(w.binding)
            except AssertionError:
                pass
            else:
                raise SystemError("an ended candidate was taken up again")
        again = pair.eligible(w.lean, w.agda, base_red=None, front=LEAN_PR, tried=j.ended)
        assert isinstance(again, pair.Refused)
        # No check of the candidate is on either head, and the ordinary queue asks each for a run on the current main.
        assert not {c.head for c in hub.checks} & {w.lean.head, w.agda.head}
    for c in (w.lean, w.agda):
        o = integrate.Obs(True, w.base, w.base, 0, c.head, c.head, True, True, True, True, None, True,
                          (integrate.Check(integrate.REQUIRED_CHECK, True, "success"),), False, True)
        assert integrate.decide(o) == integrate.Refresh(), "a change that is behind landed on its old verdict"


TESTS: Final[tuple[Callable[[World], None], ...]] = (
    test_eligibility, test_own_directories, test_conflict, test_binding, test_both_suites, test_required_checks, test_decision,
    test_evidence, test_lands, test_movement, test_interval, test_abandoned, test_failure)


def main() -> int:
    with tempfile.TemporaryDirectory(prefix="i27-") as d:
        w = make_world(os.path.join(d, "repo"))
        assert {f.__name__ for f in TESTS} == {n for n in globals() if n.startswith("test_")}, "a test isn't listed"
        for f in TESTS:
            f(w)
            print(f"ok  {f.__name__}")
        shutil.rmtree(w.path)
    return 0


if __name__ == "__main__":
    sys.exit(main())
