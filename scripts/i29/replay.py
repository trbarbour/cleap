#!/usr/bin/env python3
"""Step I29: the preflight on the refreshes of rounds 3.16 and 3.17 of doc/integration/merge-log.md. Reads only. Usage, in a full
clone with Lean 4.36.0 on the PATH:

    scripts/i29/replay.py [--cache DIR]    the tables, as Markdown; exit 1 if a frozen case comes out otherwise
    scripts/i29/replay.py --freeze         prints cases.json from the log and the history, without running the preflight

A *refresh* case is a merge that somebody really made on a landed change's branch. Its truth is that merge commit: the paths
that conflict in GitHub's merge of its parents, and those that the commit holds otherwise than that merge does. A *landing*
has the head as it was when the change first became ready, and `main` then and when it was last refreshed.
"""
from __future__ import annotations

import argparse
import json
import re
import statistics
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from datetime import datetime, timedelta, timezone
from pathlib import Path
from typing import Any, Final

sys.dont_write_bytecode = True      # before the first import from this checkout
sys.path.insert(0, str(Path(__file__).resolve().parent))
import preflight as pf    # noqa: E402

ROOT: Final = str(Path(__file__).resolve().parents[2])
CASES: Final = Path(__file__).with_name("cases.json")
BASELINE: Final = "b3d205366e05fb6bdd29e8cdbfbea76871676dc2"
SECTIONS: Final = ("3.16", "3.17")
DAY: Final = "2026-12-24T"
LISTS: Final = pf.INVENTORY_WRITES | pf.E3 | {"Audit/Library.lean", "Audit/Inventory.lean", "CleapTests.lean"}


@dataclass(frozen=True)
class Refresh:
    pr: int
    commit: str
    head: str
    main: str
    conflicted: frozenset[str]     # in GitHub's merge
    otherwise: frozenset[str]      # the commit differs from that merge here
    lean: bool


@dataclass(frozen=True)
class Landing:
    pr: int
    ready: str                     # the first readiness, UTC
    head: str                      # the branch then
    main_ready: str
    main_front: str                # the main that its last refresh took in
    lean: bool


# ---------------------------------------------------------------------------------------------------------------

def freeze(repo: pf.Repo) -> dict[str, Any]:
    log = repo.text(BASELINE, "doc/integration/merge-log.md")
    mains = [(datetime.fromisoformat(t), s) for s, t in (l.split() for l in repo.out("log", "--first-parent", "--format=%H %cI", "-120", BASELINE).splitlines())]
    landed = {int(m.group(1)): s for s, m in ((l.split(" ", 1)[0], re.search(r"#(\d+)", l)) for l in
                                              repo.out("log", "--first-parent", "--format=%H %s", "-120", BASELINE).splitlines()) if m}
    refreshes, landings = [], []
    for sec in SECTIONS:
        block = log.split(f"### {sec} ", 1)[1].split("\n### ", 1)[0]
        for l in re.findall(r"^\| (\d+ \| \d\d:\d\d \| \d\d:\d\d \| \d\d:\d\d \|.*)$", block, re.M):
            cells = [c.strip() for c in l.split("|")]
            if len(cells) < 20:
                continue        # another table
            pr, land = int(cells[0]), landed[int(cells[0])]
            lean = any(p.endswith((".lean", ".entry")) for p in repo.changed(f"{land}^1", land))
            merges = [x.split() for x in repo.out("log", "--first-parent", "--merges", "--format=%H %P", f"{land}^1..{land}^2").splitlines()]
            for sha, head, main in merges:
                tree, conflicted = repo.merge(main, head)
                refreshes.append({"pr": pr, "commit": sha, "head": head, "main": main, "conflicted": sorted(conflicted),
                                  "otherwise": sorted(repo.changed(tree, f"{sha}^{{tree}}")), "lean": lean})
            # First readiness: the log gives it as "landed" less "first ready to landing"; to the minute.
            at = datetime.fromisoformat(f"{DAY}{cells[5]}:59+00:00") - timedelta(minutes=int(cells[6]))
            own = [x.split() for x in repo.out("log", "--first-parent", "--format=%H %cI", f"{land}^1..{land}^2").splitlines()]
            then = [s for s, t in own if datetime.fromisoformat(t) <= at]
            head = then[0] if then else own[-1][0]
            landings.append({"pr": pr, "ready": at.astimezone(timezone.utc).isoformat(), "head": head, "main_ready": next(s for t, s in mains if t <= at),
                             "main_front": merges[0][2] if merges else f"{repo.commit(land + '^1')}", "lean": lean})
    return {"baseline": BASELINE, "refreshes": refreshes, "landings": landings}


def load() -> tuple[list[Refresh], list[Landing]]:
    d = json.loads(CASES.read_text())
    assert d["baseline"] == BASELINE
    return ([Refresh(**{**r, "conflicted": frozenset(r["conflicted"]), "otherwise": frozenset(r["otherwise"])}) for r in d["refreshes"]],
            [Landing(**l) for l in d["landings"]])


def short(ps: frozenset[str] | set[str]) -> str:
    return ", ".join(sorted(re.sub(r"\.lean$", "", p.rsplit("/", 1)[-1]) for p in ps)) or "-"


@dataclass(frozen=True)
class Seen:
    report: pf.Report | str        # a string: unknown, and why
    seconds: float


def look(main: str, head: str, cache: str, text: bool = False) -> Seen:
    t = time.perf_counter()
    try:
        r: pf.Report | str = pf.preflight(ROOT, main, head, text_only=text, cache=cache)
    except pf.Unavailable as e:
        r = str(e)
    return Seen(r, time.perf_counter() - t)


def edits(s: Seen) -> frozenset[str]:
    return frozenset(e.path for e in s.report.facts.tools.edits) if isinstance(s.report, pf.Report) and isinstance(s.report.facts.tools, pf.Tools) else frozenset()


def kind(s: Seen) -> str:
    return s.report.verdict.kind if isinstance(s.report, pf.Report) else "in main already" if "in the base already" in s.report else "UNKNOWN"


def conflicts(s: Seen) -> frozenset[str]:
    if kind(s) == "UNKNOWN":
        raise pf.Unavailable(str(s.report))       # else a missing commit would read as "no conflict"
    return s.report.facts.conflicted if isinstance(s.report, pf.Report) else frozenset()


def expected(r: Refresh) -> pf.Kind:
    """The right answer, from what somebody did in the merge commit."""
    repaired = (r.conflicted | r.otherwise) & LISTS
    hand = repaired - pf.INVENTORY_WRITES - pf.E3
    if r.conflicted - LISTS or hand - r.conflicted:
        return "PERSON"
    return "JOIN" if hand else "REWRITE" if repaired else "CLEAN"


def wrong(r: Refresh, s: Seen) -> tuple[str, ...]:
    """How the preflight's answer differs from the frozen case: () when it doesn't."""
    if not isinstance(s.report, pf.Report):
        return (f"no answer: {s.report}",)
    found, truth = (s.report.facts.conflicted | edits(s)) & LISTS, (r.conflicted | r.otherwise) & LISTS
    return (*((f"the conflicts are {short(s.report.facts.conflicted)}",) if s.report.facts.conflicted != r.conflicted else ()),
            *((f"the files to repair are {short(found)}",) if found != truth else ()),
            *((f"{kind(s)} for {expected(r)}",) if kind(s) != expected(r) else ()))


def lines(repo: pf.Repo, r: Refresh, a: pf.Affected) -> list[str]:
    """The lines of the trial's file, sorted. Where the tools changed nothing after the trial's merge it is the merge's."""
    tree, _ = repo.merge(r.main, r.head, r.conflicted)
    text = repo.text(tree, a.path)
    return sorted(text.splitlines()) if pf.blob_of(text.encode()) == a.trial else []


def local(repo: pf.Repo, r: Refresh, cache: str) -> tuple[frozenset[str], frozenset[str]]:
    """What a local merge would leave, with this repository's .gitattributes: the conflicts, and the generated lists that are
    wrong though git reported nothing."""
    tree, conflicted = repo.merge(r.main, r.head, pf.INVENTORY_WRITES)
    if conflicted - pf.E3 - {"Audit/Library.lean", "CleapTests.lean"}:
        return conflicted, frozenset()
    tree, _ = repo.merge(r.main, r.head, pf.INVENTORY_WRITES | conflicted)
    return conflicted, frozenset(e.path for e in pf.ask_tools(repo, tree, r.main, cache).edits) - conflicted


def report(repo: pf.Repo, cache: str) -> bool:
    refreshes, landings = load()
    with ThreadPoolExecutor(4) as pool:
        full = list(pool.map(lambda r: look(r.main, r.head, cache), refreshes))
        merged = list(pool.map(lambda r: local(repo, r, cache) if r.conflicted else (frozenset(), frozenset()), refreshes))
        text = list(pool.map(lambda r: look(r.main, r.head, cache, text=True), refreshes))

    print("| Change | Refresh | Conflicts, as GitHub merges | Wrong after a local merge, unreported | Preflight | Trial equals the commit in |\n|---|---|---|---|---|---|")
    quiet: list[Refresh] = []
    for r, f, (_, silent) in zip(refreshes, full, merged):
        if not isinstance(f.report, pf.Report):
            print(f"| {r.pr} | {r.commit[:10]} | {short(r.conflicted)} | - | {f.report} | - |")
            continue
        rep = f.report
        if not r.conflicted and not r.otherwise and kind(f) == "CLEAN":
            quiet.append(r)
            continue
        actual = repo.files(r.commit)
        same = {a.path for a in rep.affected if a.trial == actual.get(a.path)}
        moved = {a.path for a in rep.affected if a.path not in same and a.trial is not None and lines(repo, r, a) == sorted(repo.text(r.commit, a.path).splitlines())}
        print(f"| {r.pr} | {r.commit[:10]} | {short(r.conflicted)} | {short(silent)} | {kind(f)} | {len(same)} of {len(rep.affected)}"
              f"{'; the same lines in another order: ' + short(moved) if moved else ''}{'; other lines: ' + short(rest) if (rest := {a.path for a in rep.affected} - same - moved) else ''} |")
    print(f"\n{len(quiet)} refreshes were clean, needed no repair and got CLEAN: " + ", ".join(f"{r.pr}" + ("" if r.lean else " (Agda or documents)") for r in quiet) + ".")
    failures = [f"{r.pr} at {r.commit[:10]}: {w}" for r, f in zip(refreshes, full) for w in wrong(r, f)]
    failures += [f"{r.pr} at {r.commit[:10]}, text alone: other conflicts" for r, t in zip(refreshes, text) if conflicts(t) != r.conflicted]
    alarms = [r.pr for r, f in zip(refreshes, full) if kind(f) != "CLEAN" and not (r.conflicted | r.otherwise)]
    missed = [r.pr for r, f in zip(refreshes, full) if kind(f) == "CLEAN" and (r.conflicted | r.otherwise) & LISTS]
    other = {r.pr: sorted(r.otherwise - LISTS - r.conflicted) for r in refreshes if r.otherwise - LISTS - r.conflicted}
    tools_only = [r.pr for f, t, r in zip(full, text, refreshes) if (kind(f) == "CLEAN") != (kind(t) == "CLEAN")]
    print(f"False alarms: {alarms or 'none'}. Missed: {missed or 'none'}. Edits of other files in the merge commit, outside this check: {other or 'none'}. "
          f"Refreshes for which the text alone says otherwise than the tools: {tools_only or 'none'}.")
    print(f"Seconds for one, four side by side: tools median {statistics.median(f.seconds for f in full):.1f}, longest {max(f.seconds for f in full):.1f}; "
          f"text median {statistics.median(t.seconds for t in text):.2f}, longest {max(t.seconds for t in text):.2f}.\n")

    # When would each have been seen?
    lean = [l for l in landings if l.lean]
    position = {m: i for i, m in enumerate(order(repo))}
    front_time = {l.pr: position[l.main_front] for l in landings}

    def when(l: Landing) -> str:
        a, b = look(l.main_ready, l.head, cache, text=True), look(l.main_front, l.head, cache, text=True)
        ahead = [o for o in lean if o.pr != l.pr and o.ready <= l.ready and front_time[o.pr] < front_time[l.pr]
                 and not in_main(repo, o.head, l.main_ready)]
        hits = {o.pr: c for o in ahead if (c := conflicts(look(o.head, l.head, cache, text=True)))}
        fa, fb = conflicts(a), conflicts(b)
        said = fa.union(*hits.values())
        seen = ("false alarm" if said else "nothing to see") if not fb else "yes, in main" if fb == fa else \
            "yes, but only against the changes ahead" if fb == said else "in part" if fb & said else "no"
        return f"| {l.pr} | {l.ready[11:16]} | {short(fa)} | {'; '.join(f'{n}: {short(c)}' for n, c in hits.items()) or '-'} | {short(fb)} | {seen} |"
    print("| Lean change | First ready | Against main then | Against the changes ready before it and not landed | At the front | Seen at readiness |\n|---|---|---|---|---|---|")
    with ThreadPoolExecutor(4) as pool:
        print("\n".join(pool.map(when, lean)))
    print("\nOtherwise than frozen: " + ("; ".join(failures) or "none") + ".")
    return not failures


def order(repo: pf.Repo) -> list[str]:
    return repo.out("log", "--first-parent", "--reverse", "--format=%H", "-120", BASELINE).splitlines()


def in_main(repo: pf.Repo, head: str, main: str) -> bool:
    return repo.run("merge-base", "--is-ancestor", head, main, ok=(0, 1)).returncode == 0


def main() -> int:
    a = argparse.ArgumentParser()
    a.add_argument("--freeze", action="store_true")
    a.add_argument("--cache")
    o = a.parse_args()
    with tempfile.TemporaryDirectory(prefix="i29-") as d:
        repo = pf.Repo.open(ROOT, d)
        if o.freeze:
            print(json.dumps(freeze(repo), indent=1))
            return 0
        return 0 if report(repo, o.cache or f"{d}/cache") else 1


if __name__ == "__main__":
    sys.exit(main())
