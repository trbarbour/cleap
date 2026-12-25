#!/usr/bin/env python3
"""Step I37: when an earlier verdict of a self-test could stand for a landing, and how often it could have.

    scripts/i37/reuse.py        the landings of landings.json.gz whose key is the one of the commit of `main` before them

A verdict may be used again only if everything that the check reads is as it was. So a key must cover, for each check:
  - the check's own text, and that of every script it calls;
  - every module it reads, found from the imports of the tree at hand and not from a list kept from the earlier run, since a
    changed import brings in modules that the list doesn't have;
  - what no import names: for the coverage tests the audit's pins, exceptions and expected outputs;
  - the toolchain and the Lake options;
  - the machine: GitHub's runner image and Lake's environment, which no file of the tree states (`machine`).
`KEYS` gives one narrow key and one broad key. The narrow one is exact for `module_chain.py`, which copies the modules of
its closure to a project of its own. The broad one takes every file that a Lean job can see, since `lake exe coverage` loads
every module. Its cost: any change of Lean code gives another key.

This measures how often a key stays the same. It stores no verdict, and nothing here is a cache.
"""
from __future__ import annotations

import ast
import functools
import gzip
import hashlib
import json
import subprocess
import sys
from collections.abc import Callable, Mapping
from dataclasses import dataclass, field
from pathlib import Path
from typing import Final

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import lean_header  # noqa: E402

import landing_path  # noqa: E402

CHAIN_TEST: Final = "152-I18-closers"
CHAIN_FILES: Final = ("lean-toolchain", "scripts/checks-lib.sh", f"scripts/checks.d/{CHAIN_TEST}.sh", "scripts/lean_header.py",
                      "scripts/module_chain.py")


@dataclass(frozen=True)
class Tree:
    """The files of a commit: each path's identity (a Git blob), and its text on demand."""
    ids: Mapping[str, str]
    text: Callable[[str], str] = field(compare=False)


@functools.cache
def blob(identity: str) -> str:
    return subprocess.run(["git", "cat-file", "blob", identity], capture_output=True, text=True, check=True).stdout


def tree_of(commit: str) -> Tree:
    lines = subprocess.run(["git", "ls-tree", "-r", "-z", commit], capture_output=True, text=True, check=True).stdout.split("\0")
    ids = {path: meta.split()[2] for meta, path in (line.split("\t", 1) for line in lines if line)}
    return Tree(ids, lambda path: blob(ids[path]))


def tree_of_texts(files: Mapping[str, str]) -> Tree:
    return Tree({p: hashlib.sha256(t.encode()).hexdigest() for p, t in files.items()}, files.__getitem__)


def closure(tree: Tree, tops: tuple[str, ...]) -> frozenset[str]:
    """The files of the modules that `tops` reach in this tree. A module that isn't in the tree is Lean's own, and the
    toolchain covers it."""
    found: set[str] = set()
    todo = [t.replace(".", "/") + ".lean" for t in tops]
    assert all(p in tree.ids for p in todo), "a client is missing"
    while todo:
        path = todo.pop()
        if path in found or path not in tree.ids:
            continue
        found.add(path)
        todo += [m.replace(".", "/") + ".lean" for m in lean_header.parse(tree.text(path)).modules()]
    return frozenset(found)


def chain_tops(tree: Tree) -> tuple[str, ...]:
    """`CLIENTS + RUNS` of this tree's own module_chain.py: the clients have been added to."""
    said: dict[str, tuple[str, ...]] = {}
    for node in ast.parse(tree.text("scripts/module_chain.py")).body:
        if isinstance(node, ast.AnnAssign) and isinstance(node.target, ast.Name) and node.target.id in ("CLIENTS", "RUNS"):
            assert node.value is not None
            said[node.target.id] = tuple(map(str, ast.literal_eval(node.value)))
    assert said.keys() == {"CLIENTS", "RUNS"}, "module_chain.py states its clients in another way"
    return said["CLIENTS"] + said["RUNS"]


def key(tree: Tree, paths: frozenset[str], machine: str) -> str:
    """Of names and contents both: a file that comes, goes or is renamed gives another key."""
    assert paths <= tree.ids.keys(), "a file that the check reads is missing"
    return hashlib.sha256(json.dumps([machine, sorted((p, tree.ids[p]) for p in paths)]).encode()).hexdigest()


def chain_key(tree: Tree, machine: str = "") -> str:
    return key(tree, closure(tree, chain_tops(tree)) | frozenset(CHAIN_FILES), machine)


def coverage_key(tree: Tree, machine: str = "") -> str:
    return key(tree, frozenset(p for p in tree.ids if not p.startswith(("agda/", "doc/"))), machine)


KEYS: Final[Mapping[str, Callable[[Tree], str]]] = {"module chain (152)": chain_key, "every coverage test": coverage_key}


def main() -> int:
    raw = {x["pr"]: x for x in json.loads(gzip.decompress(landing_path.DATA.read_bytes()))["landings"]}
    lean = [x for x in landing_path.read(landing_path.DATA)[0] if x.route in ("Lean only", "mixed")]
    trees: dict[str, dict[str, str]] = {}
    for x in lean:
        for commit in (raw[x.pr]["base"], raw[x.pr]["merge"]):
            if commit not in trees:
                tree = tree_of(commit)
                trees[commit] = {name: f(tree) for name, f in KEYS.items()}
    for name in KEYS:
        same = [x for x in lean if trees[raw[x.pr]["base"]][name] == trees[raw[x.pr]["merge"]][name]]
        print(f"{name}: the same key as `main` before it in {len(same)} of {len(lean)} landings that ran the Lean jobs")
        if name.startswith("module chain"):
            saved = [x.run.length() - x.run.change(lambda s: 0.0 if s.what == CHAIN_TEST else s.seconds).length() for x in same]
            print(f"  the most that its reuse could save there: {landing_path.spread(saved)} s")
    return 0


if __name__ == "__main__":
    sys.exit(main())
