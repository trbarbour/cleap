#!/usr/bin/env python3
"""Tests of landing.py, on disposable local repositories. No network, no Lean, no Agda. Usage:

    scripts/i35/test_landing.py        prints one line for each test; exit 1 at the first failure
"""
from __future__ import annotations

import itertools
import subprocess
import sys
import tempfile
from collections.abc import Callable
from pathlib import Path
from typing import Final

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import landing    # noqa: E402
from landing import EVENTS, IDENTITY, MAIN, PATHS, POINTS, REFERENCE, Host, Part, Refused, Repo, Rules, Shown, Way, World, build, judge, make, race, reconcile   # noqa: E402

TODAY, EXEMPT, EARLY, STRICT, FORWARD, SERIAL = PATHS[1:]
CLOSED: Final = (REFERENCE, STRICT, FORWARD)        # no landing of somebody else gets under the tested batch


def refuses(act: Callable[[], object], why: str) -> None:
    try:
        act()
    except Refused as e:
        assert why in str(e), e
        return
    raise AssertionError(f"not refused: {why}")


def test_quiet(w: World) -> None:
    """Nothing happens: every path but the last lands the tested tree in one transition."""
    for way in PATHS:
        got, h = race(w, way, None)
        assert got == ("partial" if way is SERIAL else "landed"), (way.name, got)
        assert w.repo.tree(h.repo.tip()) == w.candidate.tree
        assert w.repo.parents(h.repo.tip())[0] == (w.candidate.base if way not in (FORWARD, SERIAL) else w.repo.parents(h.repo.tip())[0])


def test_races(w: World) -> None:
    """Every path x event x point. Before the last look everything is refused. After it, only the three ways of CLOSED keep another landing
    out; none keeps out a moved head or a withdrawn review."""
    for way, what, at in itertools.product(PATHS, EVENTS, POINTS):
        got, h = race(w, way, what, at)
        assert got == "refused" or not h.events, "a landing went past its event"
        if at == "before the last look":
            want: set[str] = {"refused"}
        elif way is SERIAL:
            want = {"partial"}
        elif what == "another landing":
            open_at = {TODAY.name: POINTS[1:3], EXEMPT.name: POINTS[1:3], EARLY.name: POINTS[2:3]}.get(way.name, ())
            want = {"untested"} if at in open_at else {"refused"}
            assert way not in CLOSED or want == {"refused"}
        elif what == "the candidate's branch moves":
            want = {"refused", "landed"}           # the pinned head, or the tested commit itself: never what the branch moved to
        else:
            want = {"stale"}
        assert got in want, (way.name, what, at, got)


def test_exact_head(w: World) -> None:
    """A head that moves too late isn't landed: the tested one is, and the change is given to a person instead of being called merged."""
    for way in (TODAY, STRICT, FORWARD):
        got, h = race(w, way, "a head moves", "after the last look")
        c, last = w.candidate, w.candidate.parts[-1]
        assert got == "stale" and not w.repo.reaches(h.repo.tip(), w.newer)
        shown = {p.pr: Shown(h.heads[p.pr], p != last, p == last) for p in c.parts}
        r = reconcile(w.repo, c, landing.landing_of(w.repo, c), shown)
        assert r.landed == tuple(p.pr for p in c.parts[:-1]) and not r.waiting and f"#{last.pr}" in r.look[0]


def test_blind_write(w: World) -> None:
    """The model notices a host that overwrites: without the expected value another landing is lost."""
    real = Repo.write

    def blind(self: Repo, new: str, expected: str) -> None:
        self.out("update-ref", MAIN, new)
    Repo.write = blind         # type: ignore[method-assign]
    try:
        race(w, REFERENCE, "another landing", "after the merge is made")
    except AssertionError as e:
        assert "overwritten" in str(e)
    else:
        raise AssertionError("a lost landing wasn't noticed")
    finally:
        Repo.write = real      # type: ignore[method-assign]


def test_push(w: World) -> None:
    """`fast_forward` is what a real `git push` does: a bare repository takes the tip from the base, and refuses it from anywhere else."""
    with tempfile.TemporaryDirectory() as d:
        hub = Repo(Path(d))
        subprocess.run(["git", "clone", "-q", "--bare", str(w.repo.path), d], check=True, env=IDENTITY)
        push = ("push", "-q", d, f"{w.candidate.tip}:{MAIN}")
        for moved in (False, True):
            start = w.repo.merge(w.candidate.base, w.other, "Merge pull request #91") if moved else w.candidate.base
            w.repo.out("push", "-q", "--force", d, f"{start}:{MAIN}")
            r = w.repo.run(*push)
            assert (r.returncode == 0) != moved, r.stderr
            assert hub.tip() == (start if moved else w.candidate.tip) and (not moved or "rejected" in r.stderr)


def test_methods(w: World) -> None:
    """Only a merge commit keeps the changes' own commits. After a squash or a rebase of the candidate `main` has the tree, and no head."""
    r, c = w.repo, w.candidate
    squash = r.out("commit-tree", c.tree, "-p", c.base, "-m", "squash")
    rebased = c.base
    for p in c.parts:
        rebased = r.out("commit-tree", r.tree(r.merge(rebased, p.head, "x")), "-p", rebased, "-m", f"change {p.pr}")
    for new in (squash, rebased):
        assert r.tree(new) == c.tree and not any(r.reaches(new, p.head) for p in c.parts)
        assert reconcile(r, c, new, {}).look[0].startswith("incident")
    merged = r.merge(c.base, c.tip, "Merge pull request #99")
    assert all(r.reaches(merged, p.head) for p in c.parts)


def test_history(w: World) -> None:
    """The aggregate merge is one step of the first-parent history, from tested tree to tested tree. The combinations in between are
    reachable, by the second parent only. A fast-forward puts each of them, untested, on the first-parent line."""
    r, c = w.repo, w.candidate
    between = {x for x in r.out("rev-list", "--first-parent", f"{c.base}..{c.tip}").splitlines()} - {c.tip}
    assert len(between) == len(c.parts) - 1
    for way, steps in ((TODAY, 1), (FORWARD, len(c.parts))):
        race(w, way, None)
        line = r.out("rev-list", "--first-parent", f"{c.base}..{MAIN}").splitlines()
        assert len(line) == steps and r.tree(line[0]) == c.tree
        assert all(r.reaches(MAIN, x) for x in between) and (between <= set(line)) == (way is FORWARD or not between)
    # Who brought what is still on record, in order, from the candidate's own merges.
    subjects = r.out("log", "--first-parent", "--reverse", "--format=%s", f"{c.base}..{c.tip}").splitlines()
    assert subjects == [f"Merge pull request #{p.pr}" for p in c.parts]


def test_build(w: World) -> None:
    r, c = w.repo, w.candidate
    assert build(r, c.base, c.parts) == c, "the same inputs give the same commit"
    if len(c.parts) > 1:
        other = build(r, c.base, tuple(reversed(c.parts)))
        assert other.tree == c.tree and other.tip != c.tip, "independent changes: one tree, and a tip for each order"
    last = c.parts[-1]
    refuses(lambda: build(r, c.base, (Part(50, w.newer), last)), "contains the later")
    refuses(lambda: build(r, c.base, (last, Part(50, last.head))), "contains the later")
    assert build(r, c.base, (last, Part(50, w.newer))).parts[1].pr == 50, "a change that builds on another one goes after it"
    race(w, REFERENCE, None)
    refuses(lambda: build(r, r.tip(), c.parts), "contained already")      # landed before

    def edit(text: str) -> str:
        blob = subprocess.run(["git", "hash-object", "-w", "--stdin"], cwd=r.path, input=text, capture_output=True, text=True, check=True, env=IDENTITY).stdout.strip()
        r.out("read-tree", c.base)
        r.out("update-index", "--add", "--cacheinfo", f"100644,{blob},old")
        return r.out("commit-tree", r.out("write-tree"), "-p", c.base, "-m", text)
    refuses(lambda: build(r, c.base, (Part(51, edit("one")), Part(52, edit("two")))), "a conflict")


def test_lost_answer(w: World) -> None:
    """The answer to the request is lost. `main` says whether it landed, also when others landed since; a second request changes nothing."""
    r, c = w.repo, w.candidate
    for way in (TODAY, STRICT, FORWARD):
        r.out("update-ref", MAIN, c.base)
        assert landing.landing_of(r, c) is None
        race(w, way, None)
        done = landing.landing_of(r, c)
        assert done is not None and r.tree(done) == c.tree
        main = r.tip()
        r.write(r.merge(main, w.other, "Merge pull request #91"), main)
        assert landing.landing_of(r, c) == (done if way is not FORWARD else c.tip)
        h = Host(r, way.rules, {p.pr: p.head for p in c.parts}, c.tip)
        refuses(lambda: way.land(h, c), "main moved")


def test_reconcile(w: World) -> None:
    """Every state that GitHub can show of the last change. Only 'its recorded head, in this landing, and marked as merged' is reported."""
    r, c = w.repo, w.candidate
    race(w, TODAY, None)
    done, last = r.tip(), c.parts[-1]
    for head, merged, is_open in itertools.product((last.head, w.newer), (False, True), (False, True)):
        if merged and is_open:
            continue
        shown = {p.pr: Shown(p.head, True, False) for p in c.parts} | {last.pr: Shown(head, merged, is_open)}
        got = reconcile(r, c, done, shown)
        assert (last.pr in got.landed) == (head == last.head and merged), (head, merged, is_open, got)
        assert (last.pr in got.waiting) == (head == last.head and is_open)
        assert len(got.landed) + len(got.waiting) + len(got.look) == len(c.parts), "each change is accounted for once"
    # Nothing landed, though every change was closed by hand: nothing is reported.
    assert reconcile(r, c, None, {p.pr: Shown(p.head, False, False) for p in c.parts}).landed == ()
    # An incident: landed on a main that wasn't tested.
    came_to, _ = race(w, TODAY, "another landing", "after the last look")
    assert came_to == "untested" and reconcile(r, c, landing.landing_of(r, c), {}).look[0].startswith("incident")


def test_judge(w: World) -> None:
    """The verdict comes from the repository, whatever the landing did."""
    r, c = w.repo, w.candidate
    h = Host(r, Rules(), {p.pr: p.head for p in c.parts}, c.tip)
    assert judge(h, c, ()) == "refused" and judge(h, c, (c.tip,)) == "landed"
    assert judge(h, c, (r.merge(c.tip, w.other, "x"),)) == "untested"
    if len(c.parts) > 1:
        assert judge(h, c, (r.merge(c.base, c.parts[0].head, "x"),)) == "partial"


def main() -> int:
    tests = [v for k, v in globals().items() if k.startswith("test_")]
    for n in (3, 2, 8):
        with tempfile.TemporaryDirectory() as d:
            w = make(Path(d), n)
            for t in tests:
                t(w)
                print(f"ok: {t.__name__}, a batch of {n}", flush=True)
    print(f"{3 * len(tests)} passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
