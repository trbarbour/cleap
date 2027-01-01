#!/usr/bin/env python3
"""Step I41: several reviewed Lean changes joined on one base, with the generated lists written once for all. **It lands nothing.**

An offline study (doc/TASK-LEAN-AFTER-625.md, I41; doc/reports/REPORT-I41.md). It works in a scratch clone of its own, never
fetches or pushes, and no script of the queue reads it. Two lists are the whole difficulty (`WHITELIST`): nearly every Lean
change adds lines to both, so git can't merge two of them, and rule 5 never lets them share a landing.

    prepare    one reviewed change on the base: what it changes there, or every reason why it stays alone
    union      the inputs of all members at once, then one run of the generator
    serial     each head merged in order, as git merges it, with a run of the generator after each; the commits of a landing
    faults     is this tree the reviewed changes, the generated lists and nothing else? It asks how the tree looks, not how it was made
    attribute  which member each line of a list comes from

The generator is the **base's** own `lake exe inventory`, so nothing of a change runs. That is sound only because a change to
the generator is refused, and what the generator is made of is read from its imports (`Store.generator`), not from a list.
"""
from __future__ import annotations

import enum
import functools
import itertools
import os
import re
import subprocess
import sys
import tempfile
from collections import Counter
from collections.abc import Iterable, Iterator, Mapping, Sequence
from contextlib import contextmanager
from dataclasses import dataclass
from pathlib import Path
from types import MappingProxyType
from typing import Final

sys.dont_write_bytecode = True
HERE: Final = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent / "i29"), str(HERE.parent / "i27"), str(HERE.parent)]
import integrate            # noqa: E402
import pair                 # noqa: E402  scripts/i27: which paths keep a change to itself
import preflight as pf      # noqa: E402  scripts/i29: the generator, built and run without the caller's credentials

EXAMPLES: Final = "Audit/InventoryExamples.lean"
IMPORTS: Final = "Cleap/Bridge/AuditAllImports.lean"
WHITELIST: Final = frozenset({EXAMPLES, IMPORTS})
LINE: Final = {EXAMPLES: re.compile(r"^    \(`(\S+), .*\),$"), IMPORTS: re.compile(r"^import (\S+)$")}
WHO: Final = "I41 scratch <i41@invalid> 0 +0000"


class Why(enum.Enum):
    CONFLICT = "it conflicts with the base outside the two lists"
    TREE = "the generator complains of its own head"
    LISTS = "its own lists aren't what the generator writes"
    GENERATOR = "it changes the generator"
    ALONE = "rule 5 tests it alone"
    LISTED = "it changes a generated list that isn't one of the two"
    OVERLAP = "two members change one path"
    DEPENDS = "one rebuilds a module that the other changes"


@dataclass(frozen=True)
class Refusal:
    why: Why
    prs: tuple[int, ...]
    what: str

    def __str__(self) -> str:
        return f"{' and '.join(f'#{n}' for n in self.prs)}: {self.why.value}: {self.what}"


@dataclass(frozen=True)
class Blob:
    mode: str
    name: str


Tree = Mapping[str, Blob]
Landed = Mapping[str, Blob | None]            # None: the path is gone


@dataclass(frozen=True)
class Generated:
    tree: str                                 # the tree with the two lists as the generator writes them
    complaints: tuple[str, ...]               # of the inventory, the company check and the duplicate check, once it has written
    wrote: frozenset[str]
    settled: bool                             # a second run writes nothing


@dataclass(frozen=True)
class Member:
    pr: int
    head: str
    landed: Landed                            # what the reviewed change does to the base, but for the two lists
    alone: str                                # the base with this change only, lists generated
    files: frozenset[str]                     # every path of the reviewed diff


@dataclass(frozen=True)
class Store:
    """A scratch clone that borrows the objects of the real one. Everything that is written goes here."""
    path: str
    repo: pf.Repo
    cache: str

    def git(self, *args: str, text: str | None = None, env: Mapping[str, str] = MappingProxyType({})) -> str:
        r = subprocess.run(["git", *args], cwd=self.path, input=text, capture_output=True, text=True, check=False,
                           env={**pf.quiet_env(self.repo.scratch), **env})
        if r.returncode != 0:
            raise integrate.ApiError(f"git {' '.join(args)[:120]}: {r.stderr.strip()[:300]}")
        return r.stdout

    def name(self, rev: str) -> str:
        return self.git("rev-parse", "--verify", rev).strip()

    def tree(self, rev: str) -> Tree:
        rows = (l.split("\t", 1) for l in self.git("ls-tree", "-r", "-z", rev).split("\0") if l)
        return {path: Blob(meta.split()[0], meta.split()[2]) for meta, path in rows}

    def blob(self, text: str) -> str:
        return self.git("hash-object", "-w", "--stdin", text=text).strip()

    def text(self, rev: str, path: str) -> str:
        return self.git("cat-file", "blob", f"{rev}:{path}")

    def changed(self, rev: str, changes: Landed) -> str:
        """The tree of `rev` with these paths replaced."""
        gone = "0" * 40
        rows = "".join(f"{b.mode if b else '0'} {b.name if b else gone}\t{p}\0" for p, b in sorted(changes.items()))
        with tempfile.NamedTemporaryFile(dir=self.repo.scratch) as index:
            env = {"GIT_INDEX_FILE": index.name + ".index"}
            self.git("read-tree", rev, env=env)
            self.git("update-index", "-z", "--index-info", text=rows, env=env)
            out = self.git("write-tree", env=env).strip()
            os.unlink(index.name + ".index")
        return out

    def commit(self, tree: str, parents: Sequence[str], message: str) -> str:
        """No clock and no name of anybody in it: the same content is the same commit."""
        lines = [f"tree {tree}", *(f"parent {p}" for p in parents), f"author {WHO}", f"committer {WHO}", "", message, ""]
        return self.git("hash-object", "-t", "commit", "-w", "--stdin", text="\n".join(lines)).strip()

    def edit(self, parent: str, texts: Mapping[str, str | None], message: str = "edit") -> str:
        """A commit on `parent` with these files written, or removed. For the made-up changes."""
        tree = self.changed(parent, {p: None if t is None else Blob("100644", self.blob(t)) for p, t in texts.items()})
        return self.commit(tree, [parent], message)

    # The generator.

    @functools.cached_property
    def _generators(self) -> dict[str, frozenset[str]]:
        return {}

    def generator(self, base: str) -> frozenset[str]:
        """Every file that decides what the generator writes or accepts, but for its inputs: its program with all it imports
        from the project, and the build files. The list that is compiled into it is one that it writes itself, and it says
        that it doesn't read it."""
        if base not in self._generators:
            self._generators[base] = (frozenset(pf.closure(self.repo, base, base)) - WHITELIST) | frozenset(pf.BUILD_FILES)
        return self._generators[base]

    def generate(self, tree: str, base: str, keep: frozenset[str] = WHITELIST) -> Generated:
        """`base`: the commit whose generator runs. `keep`: the lists that are taken over from it."""
        exe = pf.program(self.repo, base, base, self.cache)
        with tempfile.TemporaryDirectory(prefix="i41-", dir=self.repo.scratch) as d:
            self.extract(tree, d)
            old = pf.snapshot(d)
            pf.run_tool(d, exe, "--write", ".")
            new = pf.snapshot(d)
            complaints = pf.complaints(d, exe)
            pf.run_tool(d, exe, "--write", ".")
            again = pf.snapshot(d)
            wrote = frozenset(p for p in old.keys() | new.keys() if old.get(p) != new.get(p))
            lists = {p: Blob("100644", self.blob(new[p].decode())) for p in keep if p in new}
        return Generated(self.changed(tree, lists), complaints, wrote, new == again)

    def extract(self, tree: str, to: str) -> None:
        r = subprocess.run(["git", "archive", "--format=tar", tree, "--", *pf.MATERIAL], cwd=self.path, capture_output=True, check=True,
                           env=pf.quiet_env(self.repo.scratch))
        subprocess.run(["tar", "-x", "-C", to], input=r.stdout, check=True)

    def rebuilt(self, tree: str, files: Iterable[str]) -> frozenset[str]:
        """integrate.rebuild_set, in this clone."""
        paths = sorted(p for p in files if integrate.module_of(p) is not None)
        if not paths:
            return frozenset()
        r = subprocess.run([sys.executable, str(HERE.parent / "rebuild-sets.py"), "--after", tree, "--touch", *paths], cwd=self.path,
                           capture_output=True, text=True, check=True)
        first, *rest = r.stdout.splitlines()
        out = frozenset(l.strip() for l in rest if l.strip())
        assert len(out) == int(first.split()[0])
        return out


@contextmanager
def opened(source: str, cache: str | None = None) -> Iterator[Store]:
    """`cache` keeps the built generators, by the hash of what they are built from."""
    with tempfile.TemporaryDirectory(prefix="i41-store-") as d:
        clone = os.path.join(d, "clone")
        subprocess.run(["git", "clone", "-q", "--shared", "--no-checkout", source, clone], check=True, capture_output=True)
        yield Store(clone, pf.Repo.open(clone, os.path.join(d, "scratch")), cache or os.path.join(d, "cache"))


# ---------------------------------------------------------------------------------------------------------------
# One change on the base.

def difference(a: Tree, b: Tree) -> Landed:
    return {p: b.get(p) for p in a.keys() | b.keys() if a.get(p) != b.get(p)}


def prepare(s: Store, base: str, pr: int, head: str) -> Member | tuple[Refusal, ...]:
    """The reviewed change as it lands on `base` by itself."""
    since = s.git("merge-base", base, head).strip()
    files = frozenset(difference(s.tree(since), s.tree(head)))
    why: list[Refusal] = []

    def refuse(w: Why, what: Iterable[str]) -> None:
        if said := sorted(what):
            why.append(Refusal(w, (pr,), "; ".join(said[:3])))
    merge = integrate.text_merge([base, head], s.path)
    refuse(Why.CONFLICT, merge.conflicted - WHITELIST)
    refuse(Why.GENERATOR, files & (s.generator(base) | s.generator(since)))
    refuse(Why.LISTED, files & (pf.INVENTORY_WRITES - WHITELIST))
    own = pair.own_directories(base, merge.tree, files, cwd=s.path)
    refuse(Why.ALONE, {f"{w} ({p})" for p in files if (w := pair.excluded(p, own, pair.PROPOSED)) is not None})
    if integrate.memo_touched(sorted(files), integrate.memo_paths()):
        refuse(Why.ALONE, ["the memo comparison's paths"])
    # Its own head, by the generator of the `main` that it was written on: this is where a line written by hand shows. Once the
    # lists are generated again, nothing does. A change to the generator has a head that only its own generator could judge.
    if not any(r.why is Why.GENERATOR for r in why):
        mine = s.generate(head, since)
        refuse(Why.TREE, mine.complaints)
        refuse(Why.LISTS, mine.wrote & pf.INVENTORY_WRITES)
    if why:
        return tuple(why)
    before = s.tree(base)
    landed = {p: b for p, b in difference(before, s.tree(merge.tree)).items() if p not in WHITELIST}
    alone = s.generate(s.changed(base, landed), base)
    refuse(Why.TREE, (f"on the base: {c}" for c in alone.complaints))
    if near := [f"near the root: {n} modules" for n in [len(s.rebuilt(alone.tree, files))] if n >= integrate.NEAR_ROOT]:
        refuse(Why.ALONE, near)
    if why:
        return tuple(why)
    assert alone.settled
    return Member(pr, head, MappingProxyType(landed), alone.tree, files)


def apart(s: Store, members: Sequence[Member], tree: str) -> tuple[Refusal, ...]:
    """Why members that may each be joined may not be joined to each other. `tree`: one that holds them all."""
    out: list[Refusal] = []
    rebuilt = {m.pr: s.rebuilt(tree, m.landed) for m in members}
    for a, b in itertools.combinations(members, 2):
        if both := sorted(a.landed.keys() & b.landed.keys()):
            out.append(Refusal(Why.OVERLAP, (a.pr, b.pr), "; ".join(both[:3])))
        for x, y in ((a, b), (b, a)):
            if hit := sorted(rebuilt[x.pr] & {integrate.module_of(p) for p in y.landed} - {None}, key=str):
                out.append(Refusal(Why.DEPENDS, (x.pr, y.pr), str(hit[0])))
    return tuple(out)


# ---------------------------------------------------------------------------------------------------------------
# All of them.

def union(s: Store, base: str, members: Sequence[Member]) -> Generated | tuple[Refusal, ...]:
    """The inputs of all members, then one run. With one owner for each path there is no order to choose."""
    if both := [r for a, b in itertools.combinations(members, 2) if (p := sorted(a.landed.keys() & b.landed.keys()))
                for r in [Refusal(Why.OVERLAP, (a.pr, b.pr), "; ".join(p[:3]))]]:
        return tuple(both)
    out = s.generate(s.changed(base, {p: b for m in members for p, b in m.landed.items()}), base)
    if out.complaints:
        return (Refusal(Why.TREE, tuple(m.pr for m in members), "; ".join(out.complaints[:3])),)
    return apart(s, members, out.tree) or out


def serial(s: Store, base: str, members: Sequence[Member]) -> tuple[str, ...]:
    """The commits of the landing: each exact head merged by git, with the lists generated in the merge commit itself."""
    tips = [base]
    for m in members:
        merge = integrate.text_merge([tips[-1], m.head], s.path)
        assert merge.conflicted <= WHITELIST, "`union` refuses every other conflict"
        lists = s.tree(tips[-1])
        made = s.generate(s.changed(merge.tree, {p: lists[p] for p in WHITELIST}), base)
        assert not made.complaints and made.settled, made
        tips.append(s.commit(made.tree, [tips[-1], m.head], f"Merge pull request #{m.pr} at {m.head[:10]}, generated lists written again"))
    return tuple(tips[1:])


def faults(s: Store, base: str, members: Sequence[Member], tree: str) -> tuple[str, ...]:
    """What is wrong with `tree` as the landing of these members; () when it holds each reviewed change whole, the lists that the
    generator writes for it, and nothing else. A change that was dropped with its entry leaves no complaint of the generator."""
    now, before = s.tree(tree), s.tree(base)
    out: list[str] = []
    for m in members:
        out += [f"#{m.pr}: its {p} isn't the reviewed one" for p, b in sorted(m.landed.items()) if now.get(p) != b]
    owned = frozenset(p for m in members for p in m.landed)
    out += [f"{p} changed, and no member changes it" for p in sorted(difference(before, now)) if p not in owned | WHITELIST]
    made = s.generate(tree, base)
    out += [f"generator: {c}" for c in made.complaints]
    out += [f"{p} isn't what the generator writes" for p in sorted(made.wrote)]
    out += attribute(s, base, members, tree)[1]
    return tuple(out)


# ---------------------------------------------------------------------------------------------------------------
# Whose line it is.

Lines = Counter[str]


def moved(old: str, new: str) -> tuple[Lines, Lines]:
    """The lines that come and the lines that go. The order isn't looked at: the generator sorts."""
    a, b = Counter(old.splitlines()), Counter(new.splitlines())
    return b - a, a - b


def attribute(s: Store, base: str, members: Sequence[Member], tree: str) -> tuple[dict[tuple[str, str], int], tuple[str, ...]]:
    """For each list and line that comes or goes ("+ ..." or "- ..."), the one member that causes it by itself, and whose entry
    file it is. Every other case is a fault, which is said."""
    owner: dict[tuple[str, str], int] = {}
    said: list[str] = []
    for path in sorted(WHITELIST):
        def signed(rev: str) -> Counter[str]:
            come, go = moved(s.text(base, path), s.text(rev, path))
            return Counter({f"+ {l}": n for l, n in come.items()} | {f"- {l}": n for l, n in go.items()})
        mine = {m.pr: signed(m.alone) for m in members}
        whole = signed(tree)
        for line in sorted(whole.keys() | {l for c in mine.values() for l in c}):
            by = [n for n, c in mine.items() if c[line]]
            if len(by) != 1 or whole[line] != mine[by[0]][line]:
                said.append(f"{path}: `{line}` is there {whole[line]} times, and comes from {', '.join(f'#{n}' for n in by) or 'nobody'}")
                continue
            owner[path, line] = by[0]
            named = LINE[path].match(line[2:])
            m = next(m for m in members if m.pr == by[0])
            if named is None or f"Audit/examples/{named[1]}.entry" not in m.landed:
                said.append(f"{path}: `{line}` comes from #{m.pr}, which has no entry file for it")
    return owner, tuple(said)


# ---------------------------------------------------------------------------------------------------------------
# Taking it back.

def reverted(s: Store, tip: str, merge: str, base: str) -> tuple[str, frozenset[str]]:
    """`git revert -m 1 merge` on `tip`: the tree, with the lists generated by `base`'s program, and git's conflicts before that."""
    r = subprocess.run(["git", *integrate.GITHUB_MERGE, "merge-tree", "--write-tree", "--name-only", "--no-messages", "-z", f"--merge-base={merge}",
                        tip, f"{merge}^1"], cwd=s.path, capture_output=True, text=True, check=False, env=pf.quiet_env(s.repo.scratch))
    assert r.returncode in (0, 1), r.stderr
    tree, *paths = [x for x in r.stdout.split("\0") if x]
    if not frozenset(paths) <= WHITELIST:
        raise integrate.ApiError(f"a conflict outside the lists: {paths}")
    lists = s.tree(tip)
    return s.generate(s.changed(tree, {p: lists[p] for p in WHITELIST}), base).tree, frozenset(paths)
