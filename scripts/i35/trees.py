#!/usr/bin/env python3
"""Step I35: the batches that replay.py forms, really merged: do the shared lists come out right?

For every batch of a rule, in order, from `main` before the round: merge the exact heads one after another, as a candidate
would, and let the tree's own `lake exe inventory --write` rewrite the generated lists, as the queue does today. Then check:

  - no conflict is left outside the generated files, and the tool accepts the tree (it refuses a file that no list names);
  - each member's own contribution is there: every line that its change adds to a shared list, and none twice;
  - nobody else's change came in with a head;
  - the opposite order gives the same tree, if no member stands on another;
  - after the last batch, the shared files and everything else are as `main` had them after the round.

Local worktrees only; needs `lake` on the PATH and a full clone. Usage: scripts/i35/trees.py [RULE NUMBER], about two minutes
"""
from __future__ import annotations

import os
import subprocess
import sys
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Final

sys.path.insert(0, str(Path(__file__).resolve().parent))
import replay                       # noqa: E402  (it puts scripts/ on the path)
import change_routes                # noqa: E402
import integrate                    # noqa: E402
from replay import Item             # noqa: E402

SHARED: Final = sorted(replay.GENERATED | replay.REGISTERS | replay.AUDIT_LISTS)


def lines(rev: str, path: str) -> Counter[str]:
    out = subprocess.run(["git", "show", f"{rev}:{path}"], cwd=replay.ROOT, capture_output=True, text=True, check=False)
    return Counter(l.strip() for l in out.stdout.splitlines() if l.strip())


def merged(base: str, items: list[Item]) -> tuple[str, frozenset[str]]:
    """The commit that holds `items`, and the generated files that git alone couldn't merge."""
    env = {**os.environ, **integrate.CANDIDATE_IDENTITY}
    texts: set[str] = set()
    with integrate.checkout(base) as tree:
        def git(*args: str) -> str:
            return integrate.git(*args, cwd=tree, env=env)
        for i in items:
            tip = git("rev-parse", "HEAD")
            texts |= integrate.text_merge([tip, i.head], cwd=tree).conflicted      # as GitHub merges
            r = subprocess.run(["git", "merge", "-q", "--no-ff", "-m", f"#{i.pr}", i.head], cwd=tree, env=env, capture_output=True, text=True, check=False)
            if left := git("diff", "--name-only", "--diff-filter=U").split():
                raise AssertionError(f"#{i.pr}: a conflict in {left}")
            assert r.returncode == 0, r.stderr
        if any(i.suites.lean for i in items):
            assert (why := integrate.INVENTORY.write(tree)) is None, f"{[i.pr for i in items]}: {why}"
            if git("status", "--porcelain"):
                assert set(git("diff", "--name-only").split()) <= replay.GENERATED
                git("commit", "-q", "-a", "-m", "the generated files")
        return git("rev-parse", "HEAD"), frozenset(texts)


def check(base: str, tip: str, batch: list[Item]) -> str:
    items = replay.load()[1]
    foreign = [i.pr for i in items if i not in batch and integrate.ancestor_local(i.head, tip) and not integrate.ancestor_local(i.head, base)]
    lost: list[str] = []
    for i in batch:
        for p in SHARED:
            if p in i.files:
                added = lines(i.merge, p) - lines(f"{i.merge}^1", p)
                have = lines(tip, p)
                lost += [f"#{i.pr} {p}: {l}" for l in added if have[l] < 1]
    twice = [f"{p}: {l}" for p in SHARED for l, n in lines(tip, p).items() if l.startswith("import ") and n > 1]
    assert not foreign and not lost and not twice, (foreign, lost, twice)
    return "ok"


def main() -> int:
    rules = replay.ALL[int(sys.argv[1]) if len(sys.argv) > 1 else replay.ALL.index(replay.AUDIT)]
    items = {i.pr: i for i in replay.load()[1]}
    base = f"{replay.load()[1][0].merge}^1"
    main_tip = integrate.git("rev-parse", base, cwd=replay.ROOT)
    print(f"Rule: {rules.name}\n\n| Batch | Lists that several members touch | Conflicts for GitHub's merge | Opposite order |\n|---|---|---|---|")
    for prs in replay.replay(rules).batches:
        batch = [items[n] for n in prs]
        turned = len(batch) > 1 and not any(b.needs & set(prs) for b in batch)
        with ThreadPoolExecutor(2) as pool:
            one = pool.submit(merged, main_tip, batch)
            two = pool.submit(merged, main_tip, batch[::-1]) if turned else None
            tip, texts = one.result()
            same = "-" if two is None else "same tree" if not integrate.tree_diff(tip, two.result()[0], cwd=replay.ROOT) else \
                f"differs in {sorted(integrate.tree_diff(tip, two.result()[0], cwd=replay.ROOT))}"
        check(main_tip, tip, batch)
        several = [p.rsplit("/", 1)[-1] for p in SHARED if sum(p in i.files for i in batch) > 1]
        print(f"| {' + '.join(map(str, prs))} | {', '.join(several) or '-'} | {', '.join(p.rsplit('/', 1)[-1] for p in sorted(texts)) or '-'} | {same} |", flush=True)
        main_tip = tip
    other = [p for p in integrate.tree_diff(main_tip, replay.tip(), cwd=replay.ROOT) if not change_routes.suites([p]).none]
    print(f"\nFiles, but for documents, that differ from `main` after the round: {sorted(other) or 'none'}.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
