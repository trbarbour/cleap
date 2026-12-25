#!/usr/bin/env python3
"""Step I35: the tests of batch.py, on the host of model.py and, for the trees, in a local git repository that the test
makes and deletes. No network and no credentials. Usage: scripts/i35/test_batch.py"""
from __future__ import annotations

import itertools
import subprocess
import sys
import tempfile
import time
from collections.abc import Callable
from dataclasses import replace
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
sys.path.insert(0, str(Path(__file__).resolve().parent))
import batch       # noqa: E402
import change_routes   # noqa: E402
import integrate   # noqa: E402
import replay      # noqa: E402
from batch import Entry, Params, Split, Returned, Halted, Stale, Landed, NotMerged, Resumed   # noqa: E402
from model import Host, Memory, drive, entry, fails_alone, judge, never, renewed   # noqa: E402

NAMES = "ABCDEFGHIJ"
A, B, C, D, E, F, G, H, I = range(1, 10)
P8 = Params()


def eight(ready: float = 0.0) -> tuple[Entry, ...]:
    return tuple(entry(n, ready) for n in range(1, 9))


def tested(h: Host) -> list[str]:
    return ["".join(NAMES[n - 1] for n in t) for t in h.tests]


def landed(h: Host) -> list[str]:
    out, last = [], h.trees["m0"]
    for m in h.moves:
        out.append("".join(NAMES[n - 1] for n in sorted(h.trees[m.after] - last)))
        last = h.trees[m.after]
    return out


def test_parameters() -> None:
    for bad in ((0, 1.0, 1), (33, 1.0, 1), (8, -1.0, 1), (8, 3601.0, 1), (8, 0.0, -1), (8, 0.0, 4)):
        try:
            Params(*bad)
        except ValueError:
            continue
        raise AssertionError(bad)
    Params(1, 0, 0)


def test_filling() -> None:
    """Empty queue, deadline and its tie, ninth arrival, withdrawal, an expired next batch, size one, no wait."""
    none: frozenset[int] = frozenset()
    def f(es: list[Entry], now: float, p: Params = P8) -> batch.Form | batch.Fill | None:
        return batch.form(es, now, p, none, none, never)
    assert f([], 0) is None
    assert f([entry(1, 100)], 99) is None, "not ready yet"
    one = [entry(1, 100)]
    assert f(one, 100) == batch.Fill(400.0) and f(one, 399.9) == batch.Fill(400.0)
    assert isinstance(f(one, 400), batch.Form), "at the deadline it goes, alone"
    late = [entry(1, 100), entry(2, 399)]
    assert f(late, 399) == batch.Fill(400.0), "a later arrival doesn't move the deadline"
    tie = f([entry(1, 100), entry(2, 400)], 400)
    assert isinstance(tie, batch.Form) and [m.pr for m in tie.members] == [1, 2], "who arrives at the deadline is in"
    nine = f([entry(n, 0) for n in range(9, 0, -1)], 0)
    assert isinstance(nine, batch.Form) and [m.pr for m in nine.members] == list(range(1, 9)), "full at once; the ninth waits"
    assert isinstance(f(one, 100, Params(1)), batch.Form) and isinstance(f(one, 100, Params(8, 0)), batch.Form)
    # Entry 1 is withdrawn: the deadline is then that of entry 2, which is older than now minus the wait.
    assert isinstance(f([entry(2, 50)], 350), batch.Form) and f([entry(2, 200)], 350) == batch.Fill(500.0)
    # A batch that filled while the one before was tested goes at once.
    h = Host(fails_alone(()), (*(entry(n, 0) for n in range(1, 9)), entry(9, 60)))
    judge(h, drive(h, P8))
    assert tested(h) == ["ABCDEFGH", "I"] and h.moves[1].at == h.moves[0].at + 600


def test_order() -> None:
    """Who may be passed, once; who is tested alone; who waits for another."""
    none: frozenset[int] = frozenset()
    clash: Callable[[tuple[Entry, ...], Entry], str | None] = lambda ms, e: "overlap" if e.pr == 2 and any(m.pr == 1 for m in ms) else None
    es = [entry(1), entry(2), entry(3)]
    f = batch.form(es, 999, P8, none, none, clash)
    assert isinstance(f, batch.Form) and [m.pr for m in f.members] == [1, 3] and f.passed == {2} and f.left == ((2, "overlap"),)
    g = batch.form(es, 999, P8, none, frozenset({2}), clash)
    assert isinstance(g, batch.Form) and [m.pr for m in g.members] == [1] and not g.passed, "not passed a second time"
    a = batch.form([entry(1, alone="near the root"), entry(2)], 0, P8, none, none, never)
    assert isinstance(a, batch.Form) and [m.pr for m in a.members] == [1], "alone, and without waiting"
    b = batch.form([entry(1), entry(2, alone="audit"), entry(3)], 999, P8, none, none, never)
    assert isinstance(b, batch.Form) and [m.pr for m in b.members] == [1, 3]
    d = batch.form([entry(1, needs=[9]), entry(2), entry(3, needs=[2])], 999, P8, none, none, never)
    assert isinstance(d, batch.Form) and [m.pr for m in d.members] == [2, 3] and not d.passed, "a dependant behind what it needs"
    # Through a whole run: 2 is passed once by the batch of 1 and 3, and then is the oldest.
    h = Host(fails_alone(()), tuple(entry(n) for n in range(1, 5)))
    j = drive(h, Params(3, 0), clash)
    judge(h, j)
    assert tested(h) == ["ACD", "B"]


def test_eight_pass() -> None:
    h = Host(fails_alone(()), eight())
    judge(h, drive(h, P8))
    assert tested(h) == ["ABCDEFGH"] and len(h.moves) == 1


def test_only_f() -> None:
    h = Host(fails_alone([F]), eight())
    j = drive(h, P8)
    judge(h, j)
    assert tested(h) == ["ABCDEFGH", "ABCD", "EFGH", "EF", "E", "F", "GH"], tested(h)
    assert landed(h) == ["ABCD", "E", "GH"]
    back = [x for x in j.lines if isinstance(x, Returned)]
    assert [x.pr for x in back] == [F] and back[0].base == h.moves[1].after and back[0].run, "with its base and its run"


def test_most_tests() -> None:
    """All fail: 2n - 1 tests. And for every set of faulty changes up to seven, no more than that, and every good one lands."""
    h = Host(fails_alone(range(1, 9)), eight())
    judge(h, drive(h, P8))
    assert len(h.tests) == 15 == batch.most_tests(8) and not h.moves
    for n in range(1, 8):
        for bad in itertools.chain.from_iterable(itertools.combinations(range(1, n + 1), k) for k in range(n + 1)):
            h = Host(fails_alone(bad), tuple(entry(i) for i in range(1, n + 1)))
            judge(h, drive(h, P8))
            assert len(h.tests) <= batch.most_tests(n)
            assert h.trees[h.main] == set(range(1, n + 1)) - set(bad), (n, bad)


def test_interactions() -> None:
    """Every graph of pairs that fail together, on four changes, with every set that fails alone: `main` is never faulty,
    nothing is lost, and a change that comes back fails on the base that it is returned with."""
    pairs = list(itertools.combinations(range(1, 5), 2))
    for chosen in range(2 ** len(pairs)):
        edges = [frozenset(p) for k, p in enumerate(pairs) if chosen >> k & 1]
        for bits in range(16):
            alone = frozenset(n for n in range(1, 5) if bits >> (n - 1) & 1)
            def faulty(tree: frozenset[int], edges: list[frozenset[int]] = edges, alone: frozenset[int] = alone) -> bool:
                return bool(tree & alone) or any(e <= tree for e in edges)
            h = Host(faulty, tuple(entry(n) for n in range(1, 5)))
            j = drive(h, P8)
            judge(h, j)
            assert len(h.tests) <= batch.most_tests(4)
            for x in j.lines:
                if isinstance(x, Returned):
                    assert faulty(h.trees[x.base] | {x.pr}) and not faulty(h.trees[x.base])
    # The case of the brief: A and B pass alone and fail together. A lands, and B fails on the new base.
    h = Host(lambda t: {A, B} <= t, (entry(A), entry(B)))
    j = drive(h, P8)
    assert tested(h) == ["AB", "A", "B"] and landed(h) == ["A"]
    x = next(x for x in j.lines if isinstance(x, Returned))
    assert x.pr == B and h.trees[x.base] == {A} and "B" not in x.why, "the evidence names the base, not a culprit"


def test_masked() -> None:
    """A fails alone and B hides it: the batch is green, and `main` + A was never seen to fail. Tests of the tip can't show
    it. What does: A's own run, which is why `ready` asks for it, and a test of every prefix."""
    def faulty(tree: frozenset[int]) -> bool:
        return A in tree and B not in tree
    h = Host(faulty, (entry(A), entry(B)))
    judge(h, drive(h, P8))
    assert tested(h) == ["AB"] and landed(h) == ["AB"], "it lands, and nothing in the evidence tells"
    assert faulty(frozenset({A})), "the intermediate commit is faulty: a bisection that visits it is misled"


def test_odd_and_dependent() -> None:
    h = Host(fails_alone([C]), tuple(entry(n) for n in range(1, 6)))
    judge(h, drive(h, P8))
    assert tested(h) == ["ABCDE", "AB", "CDE", "C", "DE"]
    h = Host(fails_alone([B, E]), tuple(entry(n) for n in range(1, 8)))
    judge(h, drive(h, P8))
    assert tested(h) == ["ABCDEFG", "ABC", "A", "BC", "B", "C", "DEFG", "DE", "D", "E", "FG"]
    # C fails, and D and F need it, one in its own half and one in the other. Neither is tested without it.
    h = Host(fails_alone([C]), (entry(A), entry(B), entry(C), entry(D, needs=[C]), entry(E), entry(F, needs=[C])))
    j = drive(h, P8)
    judge(h, j)
    assert tested(h) == ["ABCDEF", "ABC", "A", "BC", "B", "C", "E"], tested(h)
    # C is repaired: it and its dependants go with their old age.
    h.changed[C] = renewed(entry(C), h.now)
    h.faulty = lambda t: False
    j = drive(h, P8, journal=j)
    judge(h, j)
    assert tested(h)[-1] == "CDF" and h.trees[h.main] == {A, B, C, D, E, F}


def stale_cases() -> dict[str, Callable[[Host], None]]:
    def head(h: Host) -> None:
        h.changed[C] = renewed(entry(C), h.now)

    def review(h: Host) -> None:
        h.changed[C] = Entry(C, f"h{C}", "another receipt", 0.0)

    def policy(h: Host) -> None:
        h.policy = "p2"
    return {"main moved": lambda h: h.push(f"x{h.now}"), "head": head, "review": review, "withdrawn": lambda h: h.gone.add(C), "rules": policy}


def test_stale() -> None:
    """Something changes at every moment of a run, before every step: nothing lands on evidence that no longer holds."""
    for name, change in stale_cases().items():
        for when in range(1, 40):
            h, j, n = Host(fails_alone([B]), tuple(entry(i) for i in range(1, 5))), Memory(), 0
            for n in range(1, 200):
                if n == when:
                    change(h)
                action = batch.advance(h, j, h.now, P8, never)
                if isinstance(action, batch.Wait):
                    times = [t for t in (action.until, *h.runs.values()) if t is not None and t > h.now]
                    if not times or batch.fold(j.lines).halted:
                        break
                    h.now = min(times)
            judge(h, j, foreign=name == "main moved")
            s = batch.fold(j.lines)
            want = {A, D} | ({C} if name != "withdrawn" else set())
            assert s.landed - {C} == want - {C} and (name == "withdrawn" or C in s.landed), (name, when, s)


def test_rules_change() -> None:
    """The same heads under new rules are another candidate: it gets a run of its own, though its commit is the same."""
    h, j = Host(fails_alone(()), eight()), Memory()
    while not h.tests:
        batch.advance(h, j, h.now, P8, never)
    h.now, h.policy = 300.0, "p2"
    judge(h, drive(h, P8, journal=j))
    built = [x.candidate for x in j.lines if isinstance(x, batch.Built)]
    assert len(built) == 2 and built[0].commit == built[1].commit and built[0].key != built[1].key
    assert tested(h) == ["ABCDEFGH"] * 2 and [m.at for m in h.moves] == [900.0], "not on the first run's evidence, nor at its time"


def test_new_head_new_class() -> None:
    """A member gets a head that may only be tested alone, or that no longer fits: it leaves the group, whoever it is."""
    clash: Callable[[tuple[Entry, ...], Entry], str | None] = lambda ms, e: "overlap" if e.head.endswith("'") else None
    for pr, alone, joins, want in ((B, "workflow", never, ["ABCD", "ACD", "B"]), (A, "workflow", never, ["ABCD", "A", "BCD"]),
                                   (B, None, clash, ["ABCD", "ACD", "B"])):
        h, j = Host(fails_alone(()), tuple(entry(n) for n in range(1, 5))), Memory()
        while not h.tests:
            batch.advance(h, j, h.now, Params(4, 0), joins)
        h.changed[pr] = replace(renewed(entry(pr), 1.0), alone=alone)
        h.now = 1.0
        judge(h, drive(h, Params(4, 0), joins, j))
        # A is the oldest of its group: it is built alone first, and the others go back to the queue.
        assert tested(h) == want, tested(h)


def test_lag() -> None:
    """A dependant that can be chosen 30 s after a landing is chosen then, and not at the next arrival."""
    def item(pr: int, word: float, needs: frozenset[int] = frozenset(), lag: float = 0.0) -> replay.Item:
        return replay.Item(pr, "", change_routes.Suites(True, False), f"h{pr}", "", frozenset(), word, word, needs, lag, 0, 0, 60, 0, 0, 0)
    items = {i.pr: i for i in (item(1, 0), item(2, 0, frozenset({1}), 30.0), item(3, 1000.0))}
    h = replay.Recorded(fails_alone(()), tuple(Entry(i.pr, i.head, "r", i.ready, i.needs) for i in items.values()), lambda c: 1.0, items=items, lags=(30.0,))
    h.runs["alarm", 0] = 1000.0
    judge(h, drive(h, Params(1, 0)))
    assert [m.at for m in h.moves] == [60.0, 150.0, 1060.0]


def test_race() -> None:
    """Something changes between the last look and the merge itself. What the host pins, holds; what it doesn't, doesn't."""
    es = tuple(entry(i) for i in range(1, 5))
    h = Host(fails_alone(()), es, before_merge=lambda h: h.push("x"))
    j = drive(h, P8)
    judge(h, j, foreign=True)
    assert len(h.tests) == 2 and landed(h)[-1] == "ABCD", "refused, built again on the new base, tested, landed"
    # GitHub's merge request pins the head of the candidate and not its base: the same history lands an untested tree.
    h = Host(fails_alone(()), es, before_merge=lambda h: h.push("x"), pinned=False)
    j = drive(h, P8)
    c = next(x.candidate for x in j.lines if isinstance(x, batch.Built))
    assert h.moves[-1].before != c.base and h.main not in {c.commit}, "main holds a tree that no run has seen"
    # A review that is revoked in the same interval is seen by nobody but a host that asks for it itself.
    h = Host(fails_alone(()), es, before_merge=lambda h: h.gone.add(C))
    j = drive(h, P8)
    assert C in batch.fold(j.lines).landed and C not in h.entries(), "the base is pinned, a member's review isn't"


def test_infrastructure() -> None:
    """Failures that aren't the change's: one retry of the same candidate if the cause is known, else a person."""
    once: Callable[[batch.Candidate, int], batch.Kind | None] = lambda c, k: "transient" if k == 1 else None
    h = Host(fails_alone(()), eight(), kinds=once)
    j = drive(h, P8)
    judge(h, j)
    assert tested(h) == ["ABCDEFGH"] * 2 and landed(h) == ["ABCDEFGH"]
    assert sum(isinstance(x, batch.Built) for x in j.lines) == 1, "the same candidate, not a new one"
    h = Host(fails_alone([A]), eight(), kinds=lambda c, k: "transient")
    j = drive(h, P8)
    assert len(h.tests) == 2 and isinstance(j.lines[-1], Halted) and not h.moves
    for kind in ("cancelled", "missing", "unknown"):
        h = Host(fails_alone(()), eight(), kinds=lambda c, k, kind=kind: kind)   # type: ignore[misc]
        j = drive(h, P8)
        assert len(h.tests) == 1 and isinstance(j.lines[-1], Halted) and not h.moves, kind
    # After a person's word the same candidate is judged again; still nothing lands without a green run.
        j.lines.append(Resumed(h.now))
        j = drive(h, P8, journal=j)
        assert isinstance(j.lines[-1], Halted) and not h.moves


def test_evidence() -> None:
    """A green verdict that is about another commit, or that lacks a check, isn't one."""
    c = batch.Candidate("m0", (batch.Member(1, "h1", "r1"),), "c1", "t1", ("build", "all green"), "p1")
    s = batch.State(pending=((1,),), active=batch.Active(c, attempt=1))
    def d(v: batch.Verdict) -> batch.Action:
        return batch.decide(s, batch.World("m0", None, {1: entry(1)}, "p1", v), 0, P8, never)
    full = frozenset(c.checks)
    assert d(batch.Verdict("green", "9", "c1", full)) == batch.Merge("9")
    assert isinstance(d(batch.Verdict("green", "9", "c2", full)), batch.Halt)
    for missing in c.checks:
        assert isinstance(d(batch.Verdict("green", "9", "c1", full - {missing})), batch.Halt)
    assert isinstance(d(batch.Verdict("running")), batch.Wait)


def test_red_and_reconciled() -> None:
    h = Host(fails_alone(()), eight(), red="its run failed")
    j = drive(h, P8)
    assert isinstance(j.lines[-1], Halted) and not h.tests
    # A landed pull request that the host still shows as open: no next batch before it is settled.
    h = Host(fails_alone(()), (*eight(), entry(9)), slow=frozenset({C}))
    j = drive(h, P8)
    assert tested(h) == ["ABCDEFGH"] and isinstance(j.lines[-1], Halted) and "#3" in j.lines[-1].why
    h.slow = frozenset()
    j.lines.append(Resumed(h.now))
    judge(h, drive(h, P8, journal=j))
    assert tested(h)[-1] == "I"


def test_conflict() -> None:
    """A change that no longer merges goes back to its owner without a run; the others go on."""
    h = Host(fails_alone(()), eight(), conflicts=lambda tree, e: "Library.lean" if e.pr == D else None)
    j = drive(h, P8)
    judge(h, j)
    assert tested(h) == ["ABCEFGH"] and [x.pr for x in j.lines if isinstance(x, Returned)] == [D]


def test_crashes() -> None:
    """A crash before and after every journal line and every effect, in histories with failures, a retry and a stale base.
    The journal and the host end as they do without a crash, but for what the crash itself explains."""
    def histories() -> list[Callable[[], Host]]:
        es = tuple(entry(i) for i in range(1, 7))
        return [lambda: Host(fails_alone([B, F]), es),
                lambda: Host(lambda t: {A, D} <= t, es, kinds=lambda c, k: "transient" if k == 1 and len(c.prs) == 3 else None),
                lambda: Host(fails_alone([C]), es, before_merge=lambda h: h.push("x"))]
    points, halts = 0, 0
    for make in histories():
        calm = make()
        drive(calm, P8)
        for at in range(1, calm.ticks + 1):
            h = make()
            h.crash_at = at
            j = drive(h, P8)
            if isinstance(j.lines[-1], Halted):        # the refusal got lost, and `main` had moved: a person looks at the request
                halts += 1
                assert "without an answer" in j.lines[-1].why
                key = next(x.key for x in reversed(j.lines) if isinstance(x, batch.Landing))
                j.lines += [NotMerged(h.now, key, "looked up by a person"), Resumed(h.now)]
                j = drive(h, P8, journal=j)
            judge(h, j, foreign=True)
            points += 1
            assert h.trees[h.main] == calm.trees[calm.main] and h.tests == calm.tests, "no change lost, no run twice"
            assert [m.after for m in h.moves] == [m.after for m in calm.moves], "no landing twice"
            keys = [x.key for x in j.lines if isinstance(x, Landed)]
            assert len(keys) == len(set(keys))
    assert points > 60 and 1 <= halts <= 2, (points, halts)


def test_journal() -> None:
    """The state is the journal's: every prefix folds, and a journal that says what can't be is refused."""
    h = Host(fails_alone([F]), eight())
    j = drive(h, P8)
    states = [batch.fold(j.lines[:k]) for k in range(len(j.lines) + 1)]
    assert all(batch.step(a, line) == b for a, line, b in zip(states, j.lines, states[1:]))
    k = next(i for i, x in enumerate(j.lines) if isinstance(x, Landed))
    for wrong in ([*j.lines[:k + 1], j.lines[k]], [x for x in j.lines if not isinstance(x, Split)], j.lines[1:]):
        try:
            batch.fold(wrong)
        except AssertionError:
            continue
        raise AssertionError("an impossible journal was read")
    assert not any(isinstance(x, Stale) for x in j.lines)


def test_trees() -> None:
    """Exact heads merged in order in git: every head is an ancestor of the tip, and first parents lead back to the base."""
    with tempfile.TemporaryDirectory() as d:
        def git(*args: str) -> str:
            who = ("-c", "user.name=i35", "-c", "user.email=i35@invalid", "-c", "init.defaultBranch=main")
            return subprocess.run(["git", *who, *args], cwd=d, capture_output=True, text=True, check=True).stdout.strip()
        git("init", "-q")
        Path(d, "list").write_text("a\n\n\n\nz\n")
        git("add", ".")
        git("commit", "-qm", "base")
        base, heads = git("rev-parse", "HEAD"), []
        for n in range(1, 5):
            git("checkout", "-q", "--detach", base)
            Path(d, f"f{n}").write_text(str(n))
            if n == 4:
                Path(d, "f1").write_text("another")
            git("add", ".")
            git("commit", "-qm", f"change {n}")
            heads.append(git("rev-parse", "HEAD"))
        def build(order: list[str]) -> str:
            tip = base
            for h in order:
                m = integrate.text_merge([tip, h], cwd=d)
                assert not m.conflicted, m.conflicted
                tip = git("commit-tree", m.tree, "-p", tip, "-p", h, "-m", "merge")
            return tip
        tips = [build(list(p)) for p in itertools.permutations(heads[:3])]
        assert len({git("rev-parse", f"{t}^{{tree}}") for t in tips}) == 1, "independent changes: every order gives one tree"
        for t in tips:
            assert git("rev-parse", f"{t}~3") == base
            for h in heads[:3]:
                git("merge-base", "--is-ancestor", h, t)
        assert integrate.text_merge([tips[0], heads[3]], cwd=d).conflicted == {"f1"}


def main() -> int:
    tests = [v for k, v in sorted(globals().items()) if k.startswith("test_") and callable(v)]
    for t in tests:
        start = time.monotonic()
        t()
        print(f"ok {t.__name__} ({time.monotonic() - start:.1f} s)")
    print(f"{len(tests)} tests pass")
    return 0


if __name__ == "__main__":
    sys.exit(main())
