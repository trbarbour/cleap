#!/usr/bin/env python3
"""Step I14, E3 (doc/TASK-I14.md): modules that must not depend on others, by the import graph.

Reads the prohibitions of scripts/import-bounds.txt, and the graph as scripts/rebuild-sets.py reads it. For each
prohibition that is broken it prints a shortest path of imports. A module named in the list that the tree doesn't
have is an error too: a renamed module must not turn its prohibition into nothing.

Usage: import-bounds.py [TREE [LIST]]    default: this repository, and TREE/scripts/import-bounds.txt
Exit: 0 all hold; 1 one is broken; 2 the list can't be used.
"""
from __future__ import annotations

import importlib.util
import os
import sys
from collections import deque
from dataclasses import dataclass

HERE = os.path.dirname(os.path.abspath(__file__))


def load_graph_reader():
    spec = importlib.util.spec_from_file_location('rebuild_sets', os.path.join(HERE, 'rebuild-sets.py'))
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


@dataclass(frozen=True)
class Bound:
    module: str
    forbidden: str
    why: str


class BadList(Exception):
    """The list of prohibitions can't be used."""


def parse(text: str) -> list[Bound]:
    out: list[Bound] = []
    for n, line in enumerate(text.split('\n'), 1):
        if not line.strip() or line.startswith('#'):
            continue
        parts = [p.strip() for p in line.split('|')]
        if len(parts) != 3 or not all(parts):
            raise BadList(f'line {n} is not `MODULE | FORBIDDEN | why`: {line}')
        out.append(Bound(*parts))
    if not out:
        raise BadList('no prohibition in the list')
    return out


def path(imports: dict[str, set[str]], start: str, goal: str) -> list[str] | None:
    """A shortest path of imports from `start` to `goal`; None if there is none."""
    before: dict[str, str | None] = {start: None}
    todo = deque([start])
    while todo:
        m = todo.popleft()
        if m == goal:
            out = [m]
            while (p := before[out[-1]]) is not None:
                out.append(p)
            return out[::-1]
        for i in sorted(imports[m]):
            if i not in before:
                before[i] = m
                todo.append(i)
    return None


def main(argv: list[str]) -> int:
    tree = os.path.abspath(argv[1]) if len(argv) > 1 else os.path.dirname(HERE)
    listed = argv[2] if len(argv) > 2 else os.path.join(tree, 'scripts', 'import-bounds.txt')
    reader = load_graph_reader()
    reader.ROOT = tree
    importers: dict[str, set[str]] = reader.graph('WORKTREE')
    imports: dict[str, set[str]] = {m: set() for m in importers}
    for m, users in importers.items():
        for u in users:
            imports[u].add(m)
    try:
        with open(listed, encoding='utf-8') as f:
            bounds = parse(f.read())
        for b in bounds:
            for m in (b.module, b.forbidden):
                if m not in imports:
                    raise BadList(f'the tree has no module {m}')
    except (OSError, BadList) as e:
        print(f'import-bounds: {listed}: {e}', file=sys.stderr)
        return 2
    broken = 0
    for b in bounds:
        p = path(imports, b.module, b.forbidden)
        if p is not None:
            broken += 1
            print(f'import-bounds: {b.module} must not depend on {b.forbidden} ({b.why}):\n  ' + '\n  imports '.join(p),
                  file=sys.stderr)
    if broken:
        return 1
    print(f'import-bounds: {len(bounds)} prohibitions hold')
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
