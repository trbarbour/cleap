#!/usr/bin/env python3
"""Step I41: the tables of doc/reports/REPORT-I41.md 2 to 5. Reads a full clone, writes only to a scratch one. Needs Lean 4.36.0 on the PATH.

    scripts/i41/reconstruct.py [--cache DIR] > tables.md        about a quarter of an hour on 4 cores
    scripts/i41/reconstruct.py --heads NAME BRANCH              makes the joined commit and puts it on a branch of the clone NAME, for a full build
"""
from __future__ import annotations

import itertools
import statistics
import subprocess
import sys
import time
from collections.abc import Mapping, Sequence
from typing import Final

import reconcile as r            # first: it says where the others are
import batch_pilot
import integrate
from cases import AFTER_TWO, ALONE, BASE, CONTROLS, EVEN, EVEN_ENTRY, HEADS, git_alone, tried
from reconcile import EXAMPLES, IMPORTS, WHITELIST, Blob, Member, Store

SOURCE: Final = str(r.HERE.parents[1])


def members(s: Store) -> dict[int, Member]:
    out: dict[int, Member] = {}
    for n, head in HEADS.items():
        m = r.prepare(s, s.name(BASE), n, s.name(head))
        assert isinstance(m, Member), m
        out[n] = m
    return out


def joined(s: Store, ms: Sequence[Member]) -> str:
    u = r.union(s, s.name(BASE), ms)
    assert isinstance(u, r.Generated) and u.settled, u
    return u.tree


def last_tree(s: Store, commits: Sequence[str]) -> str:
    return s.name(f"{commits[-1]}^{{tree}}")


def orders(s: Store, ms: Mapping[int, Member]) -> None:
    base = s.name(BASE)
    print("## One after another, and all at once\n\n| Changes | Orders | Different trees | The union's tree | Is it one of them | Faults | Lines with one owner |\n|---|---:|---:|---|---|---|---:|")
    for size in (2, 4):
        for some in itertools.combinations(ms.values(), size):
            u = joined(s, some)
            trees = {last_tree(s, r.serial(s, base, o)) for o in itertools.permutations(some)}
            owner, _ = r.attribute(s, base, some, u)
            print(f"| {', '.join(f'#{m.pr}' for m in some)} | {len(list(itertools.permutations(some)))} | {len(trees)} | `{u[:12]}` | "
                  f"{'yes' if u in trees else 'NO'} | {len(r.faults(s, base, some, u))} | {len(owner)} |", flush=True)
    two = joined(s, [ms[632], ms[634]])
    print(f"\n`main` after #632 and #634 had really landed: `{s.name(AFTER_TWO + '^{tree}')[:12]}`, the union of the two: `{two[:12]}`.")
    print("\n| Lines of the two lists by member | " + " | ".join(f"#{n}" for n in ms) + " |\n|---|" + "---:|" * len(ms))
    owner, _ = r.attribute(s, base, list(ms.values()), joined(s, list(ms.values())))
    for path in (EXAMPLES, IMPORTS):
        print(f"| `{path}` | " + " | ".join(str(sum(p == path and by == n for (p, _), by in owner.items())) for n in ms) + " |")


def derived(s: Store, ms: Mapping[int, Member]) -> None:
    """Is each list a function of the other files alone? The same tree with something else in the two."""
    base, whole = s.name(BASE), joined(s, list(ms.values()))
    texts = {p: s.text(whole, p) for p in WHITELIST}
    old = {p: s.text(base, p) for p in WHITELIST}
    marked = {p: f"<<<<<<< a\n{old[p]}=======\n{texts[p]}>>>>>>> b\n" for p in WHITELIST}
    starts: dict[str, dict[str, str]] = {
        "the base's": old, "one member's": {p: s.text(ms[639].alone, p) for p in WHITELIST}, "both sides' lines, unsorted": {p: texts[p] + "" .join(
            f"{l}\n" for l in reversed(old[p].splitlines()) if l.startswith("import ")) for p in WHITELIST},
        "empty": dict.fromkeys(WHITELIST, ""), "a file of another kind": dict.fromkeys(WHITELIST, "import Cleap.Bridge.AuditAll\nimport Nowhere\n"),
        "git's conflict markers": marked}
    print("\n## What stood in the two lists before\n\n| Before | The same tree | After one more run | Complaints after the first |\n|---|---|---|---|")
    for name, ts in starts.items():
        g = s.generate(s.changed(whole, {p: Blob("100644", s.blob(t)) for p, t in ts.items()}), base)
        again = s.generate(g.tree, base).tree
        print(f"| {name} | {'yes' if g.tree == whole else 'NO'} | {'yes' if again == whole else 'NO'} | {'; '.join(g.complaints)[:110] or '-'} |", flush=True)


def controls(s: Store) -> None:
    print("\n## What must stay apart\n\n| Change | Refused because | Would git see a conflict outside the lists | Would the generator complain after writing |\n|---|---|---|---|")
    for c in CONTROLS:
        heads = c.heads(s)
        why = tried(s, heads)
        assert c.why in {x.why for x in why}, (c.name, why)
        merges, silent = git_alone(s, heads)
        print(f"| {c.name} | {'; '.join(dict.fromkeys(x.why.value for x in why))} | {'no' if merges else 'yes'} | {'no' if silent else 'yes'} |", flush=True)
    said = r.prepare(s, s.name(BASE), ALONE[0], s.name(ALONE[1]))
    assert not isinstance(said, Member)
    live(s)
    print(f"\n#{ALONE[0]} as it was reviewed:\n\n" + "\n".join(f"- {x}" for x in said))


def live(s: Store) -> None:
    """What the live tool's own functions say, run in the scratch clone."""
    ms = members(s)
    base, some = s.name(BASE), list(ms.values())
    whole = r.serial(s, base, some)[-1]
    lossy = s.commit(losses(s, ms)["one theorem renamed in #639's module"], [s.name(f"{whole}^1"), some[-1].head], "lossy")
    category = len(s.rebuilt(base, ["Cleap/Category.lean"]))
    built = batch_pilot.build(base, [(m.pr, m.head, "a member") for m in some[:2]], cwd=s.path)
    print(f"\n## The live tool\n\n- `build` on #632 and #634: {built}\n- `exactly` on the joined commit: {batch_pilot.exactly(base, whole, HEADS.values(), cwd=s.path)}"
          f"\n- `exactly` on the one whose theorem was renamed: {batch_pilot.exactly(base, lossy, HEADS.values(), cwd=s.path)}"
          f"\n- modules that an edit of `Cleap/Category.lean` rebuilds: {category}; the live tool lands a change alone from {integrate.NEAR_ROOT}")


def losses(s: Store, ms: Mapping[int, Member]) -> dict[str, str]:
    """Trees that hold the four but for something that the generator doesn't miss."""
    base, some = s.name(BASE), list(ms.values())
    whole = joined(s, some)
    text = s.text(whole, EVEN)
    reason = s.text(whole, EVEN_ENTRY)
    before = s.tree(base)
    gone = {p: before.get(p) for p in ms[639].landed}
    program = "scripts/m36/run.sh"
    def write(texts: Mapping[str, str | None]) -> str:
        return s.generate(s.changed(whole, {p: None if t is None else Blob("100644", s.blob(t)) for p, t in texts.items()}), base).tree
    return {
        "nothing": whole,
        "#639 dropped whole, with its entries": s.generate(s.changed(whole, gone), base).tree,
        "#639's module and its test dropped, with their entries": write({EVEN: None, EVEN_ENTRY: None, EVEN.replace("Even", "Tests"): None, EVEN_ENTRY.replace("Even", "Tests"): None}),
        "one theorem renamed in #639's module": write({EVEN: text.replace("theorem project_iff", "theorem project_iff'", 1)}),
        "the reason in #639's entry shortened": write({EVEN_ENTRY: reason[:20].strip() + "\n"}),
        "one of #639's scripts dropped": write({program: None}),
        "a file more, which nobody changes": write({"doc/reports/REPORT-M36B.md": "# made up\n"}),
        "a module and an entry more, which nobody adds": write({"Cleap/Bridge/I41Made.lean": "", "Audit/examples/Cleap.Bridge.I41Made.entry": "\n"}),
    }


def lost(s: Store, ms: Mapping[int, Member]) -> None:
    base, some = s.name(BASE), list(ms.values())
    print("\n## A reviewed change that got lost\n\n| Missing or changed in the joined tree | The generator's complaints | Faults found by comparing with the reviewed heads | The first |\n|---|---:|---:|---|")
    for name, tree in losses(s, ms).items():
        found = r.faults(s, base, some, tree)
        g = s.generate(tree, base)
        print(f"| {name} | {len(g.complaints) + len(g.wrote)} | {len(found)} | {found[0] if found else '-'} |", flush=True)


def back(s: Store, ms: Mapping[int, Member]) -> None:
    base, some = s.name(BASE), list(ms.values())
    print("\n## Taking a landing back\n\n| What is taken back | git's conflicts | The tree is the expected one |\n|---|---|---|")

    def row(name: str, got: tuple[str, frozenset[str]], want: str) -> None:
        print(f"| {name} | {', '.join(sorted(got[1])) or 'none'} | {'yes' if got[0] == want else 'NO'} |", flush=True)
    tips = r.serial(s, base, some)
    landing = s.commit(last_tree(s, tips), [base, tips[-1]], "the landing")
    row("the landing of all four, at once", r.reverted(s, landing, landing, base), s.name(f"{base}^{{tree}}"))
    for m, tip in zip(some, tips):
        row(f"#{m.pr} alone out of the four", r.reverted(s, landing, tip, base), joined(s, [x for x in some if x is not m]))
    three = r.serial(s, base, some[:3])
    first = s.commit(last_tree(s, three), [base, three[-1]], "the landing of three")
    later = r.serial(s, first, some[3:])
    row("the landing of the first three, after #639 has landed on it", r.reverted(s, later[-1], first, base), some[3].alone)


def costs(s: Store, ms: Mapping[int, Member]) -> None:
    base, some = s.name(BASE), list(ms.values())
    whole = joined(s, some)

    def timed(n: int) -> list[float]:
        out = []
        for _ in range(n):
            t = time.perf_counter()
            s.generate(whole, base)
            out.append(time.perf_counter() - t)
        return out
    t = time.perf_counter()
    r.faults(s, base, some, whole)
    check = time.perf_counter() - t
    xs = timed(5)
    print(f"\n## Seconds\n\nOne run of the generator with its checks and a second run: median {statistics.median(xs):.1f}, longest {max(xs):.1f} of 5. "
          f"The comparison with the reviewed heads, for four: {check:.1f}.")


def heads(clone: str, branch: str) -> int:
    """The joined commit with the four heads as ancestors, in another clone of this repository."""
    with r.opened(SOURCE) as s:
        tip = r.serial(s, s.name(BASE), list(members(s).values()))[-1]
        subprocess.run(["git", "push", "-q", clone, f"{tip}:refs/heads/{branch}"], cwd=s.path, check=True)
        print(tip, s.name(f"{tip}^{{tree}}"))
    return 0


def main() -> int:
    a = sys.argv[1:]
    if len(a) == 3 and a[0] == "--heads":
        return heads(a[1], a[2])
    if a and (len(a) != 2 or a[0] != "--cache"):
        print(__doc__, file=sys.stderr)
        return 2
    with r.opened(SOURCE, a[1] if a else None) as s:
        ms = members(s)
        print(f"Base `{BASE[:12]}`. The generator there: {', '.join(f'`{p}`' for p in sorted(s.generator(s.name(BASE))))}.\n")
        for part in (orders, derived, lost, back, costs):
            part(s, ms)
        controls(s)
    return 0


if __name__ == "__main__":
    sys.exit(main())
