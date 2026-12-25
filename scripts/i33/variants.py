#!/usr/bin/env python3
"""Step I33: five ways to say "this fixture is forgotten", each against what a change's checks really build. Reads commits only.

    scripts/i33/variants.py [REV]            Markdown: the fixtures of REV (HEAD), and what each way says of them
    scripts/i33/variants.py --history [REV]  the same over all landings on main up to REV and the heads of their branches; needs the whole history

What is really built comes from scripts/i30/census.py: the targets of lakefile.toml with their import graphs, and the targets that CI's
scripts name. Step I30 compared it with a build from nothing (872 of 872 modules); trial.py does so again. `heads` is the rule of
rule.patch (`fixtureHead`, `forgottenFixtures`), written a second time here so that the two can be compared.
"""
from __future__ import annotations

import argparse
import re
import sys
from collections import Counter
from collections.abc import Callable, Iterable
from dataclasses import dataclass
from pathlib import Path
from typing import Final

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "i30"))
import census as cs     # noqa: E402

BASELINE: Final = "79a398021e8580004d2914a72fb4c4fef28a9ad3"
ROOT: Final = str(Path(__file__).resolve().parents[2])
BRIDGE: Final = "Cleap/Bridge/"


@dataclass(frozen=True)
class View:
    """One commit, as far as fixtures go. Paths."""
    fixtures: frozenset[str]
    built: frozenset[str]                        # by `lake build`, or by a target that CI's scripts build at each change
    default: frozenset[str]                      # by `lake build` alone
    graph: cs.Graph

    def reached(self, heads: Iterable[str]) -> frozenset[str]:
        return self.graph.closure("", [h for h in heads if h in self.graph.tree.texts])

    def direct(self) -> frozenset[str]:
        found = cs.imports(self.graph.tree.texts.get("CleapTests.lean", ""))
        return frozenset(q for m in found if (q := self.graph.file("", m)) is not None) if isinstance(found, tuple) else frozenset()

    def bridge(self) -> list[str]:
        return [p for p in self.graph.tree.texts if p.startswith(BRIDGE) and p.endswith(".lean")]


def view(tree: cs.Tree) -> View:
    c = cs.census(tree)
    default = frozenset(r.path for r in c.rows if r.build == "default")
    named = frozenset(r.path for r in c.rows if r.build == "explicit" and r.often == "each change")
    return View(frozenset(r.path for r in c.rows if r.role == "fixture"), default | named, default, cs.Graph.of(tree, cs.targets(tree)))


# Each way: the fixtures that it takes for built. The others it reports.
WAYS: Final[dict[str, tuple[str, Callable[[View], frozenset[str]]]]] = {
    "direct": ("`CleapTests.lean` imports it itself", View.direct),
    "tests": ("`CleapTests` reaches it", lambda v: v.reached(["CleapTests.lean"])),
    "two": ("`CleapTests` or `AuditFixtures` reaches it", lambda v: v.reached(["CleapTests.lean", "AuditFixtures.lean"])),
    "heads": ("**one of these or a module of `Cleap.Bridge` reaches it**", lambda v: v.reached(["CleapTests.lean", "AuditFixtures.lean", *v.bridge()])),
    "targets": ("a default target of `lakefile.toml` reaches it", lambda v: v.default),
}


@dataclass(frozen=True)
class Said:
    reported: frozenset[str]
    wrong: frozenset[str]                        # reported, and built
    missed: frozenset[str]                       # not reported, and built by nothing


def judge(v: View) -> dict[str, Said]:
    out = {}
    for name, (_, way) in WAYS.items():
        reported = v.fixtures - way(v)
        out[name] = Said(reported, reported & v.built, (v.fixtures - v.built) - reported)
    return out


def names(paths: Iterable[str]) -> str:
    return ", ".join(f"`{cs.graph_name(p)}`" for p in sorted(paths)) or "none"


def one(rev: str) -> int:
    v = view(cs.read_tree(ROOT, rev))
    print(f"{len(v.fixtures)} fixtures; {len(v.fixtures & v.default)} built by `lake build`, {len(v.fixtures & v.built - v.default)} by another target of CI's scripts, "
          f"not built: {names(v.fixtures - v.built)}\n\n| Not forgotten if | Reported | Of them built after all |\n|---|---|---|")
    for name, s in judge(v).items():
        print(f"| {WAYS[name][0]} | {len(s.reported)}: {names(s.reported)} | {len(s.wrong)} |")
        assert not s.missed, (name, s.missed)
    return 0


def history(rev: str) -> int:
    known: dict[str, str] = {}
    log = cs.git(ROOT, "log", "--first-parent", "--format=%H %P", rev).decode().splitlines()
    commits = list(dict.fromkeys(c for l in log for c in (l.split()[0], *l.split()[2:3])))
    seen: Counter[str] = Counter()
    wrong: dict[str, Counter[str]] = {w: Counter() for w in WAYS}
    missed: dict[str, Counter[str]] = {w: Counter() for w in WAYS}
    unbuilt: Counter[str] = Counter()
    unread = read = 0
    for c in commits:
        try:
            v = view(cs.read_tree(ROOT, c, known))
        except cs.Unknown:
            unread += 1
            continue
        if not v.fixtures:
            continue
        read += 1
        seen.update(v.fixtures)
        unbuilt.update(v.fixtures - v.built)
        for name, s in judge(v).items():
            wrong[name].update(s.wrong)
            missed[name].update(s.missed)
    print(f"{len(commits)} commits, {unread} can't be read, {read} have fixtures: {len(seen)} different ones. Never built at some commit: {names(unbuilt)}.\n")
    print("| Not forgotten if | Built fixtures that it reports: different ones, times | Unbuilt ones that it misses |\n|---|---:|---:|")
    for name in WAYS:
        print(f"| {WAYS[name][0]} | {len(wrong[name])}, {sum(wrong[name].values())} | {len(missed[name])}, {sum(missed[name].values())} |")
    for name in WAYS:
        if name != "tests" and wrong[name] and len(wrong[name]) < 12:
            print(f"\n{name}: {names(wrong[name])}")
    return 0


def main() -> int:
    a = argparse.ArgumentParser()
    a.add_argument("--history", action="store_true")
    a.add_argument("rev", nargs="?", default="HEAD")
    o = a.parse_args()
    assert re.fullmatch(r"[\w./-]+", o.rev)
    return history(o.rev) if o.history else one(o.rev)


if __name__ == "__main__":
    sys.exit(main())
