#!/usr/bin/env python3
"""Step M41: checks the runs of `m41` without Lean, and compares them with those of step M34's finder.

    summary.py DIR [--z3] [--write]

DIR has for each set the run `.tree` of `m34` with 20 splits, and the runs `.none`, `.lower`, `.pairs`, `.both` and `.more` of `m41`. The last is `both` with 100
facts, and all others have 60. There are three runs of each, `.1` to `.3`, and the time is their median. Each derivation is worked out by `scripts/m26/join.py`, and each point is put into the rows. What step M30 answers must stay
as it is in every run, and no two runs may contradict each other. `gained.tsv` beside this file has the derivations of all requests that step M30 leaves open
and `both` or `more` excludes; `--write` writes it. `--z3` (the package z3-solver) asks Z3 about the requests that neither finder settles. That is an observation
from outside: nothing else rests on it."""
import importlib.util
import sys
from collections import Counter
from collections.abc import Callable
from pathlib import Path
from typing import Any, NamedTuple

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent / "m34"), str(HERE.parent / "m26")]
spec = importlib.util.spec_from_file_location("m34summary", HERE.parent / "m34" / "summary.py")
assert spec and spec.loader
m34: Any = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m34)

OLD = ("known", "permuted", "neighbours", "fresh", "wide", "new", "small", "coupled", "wider")
GROUPS = {"step M34's sets": OLD, "neighbours of the eleven": ("near",), "new draws": ("small2", "coupled2", "wide2", "wider2")}
RUNS = ("none", "lower", "pairs", "both", "more")
GAINED = HERE / "gained.tsv"


class Run(NamedTuple):
    reply: str
    rounds: int
    steps: int
    facts: int
    micros: int
    lines: int
    uses: int
    evidence: str


def read(path: Path, asked: list[Any]) -> list[Run]:
    runs = []
    for text, r in zip(path.open(), asked, strict=True):
        name, value, reply, rounds, steps, facts, micros, size, evidence = text.rstrip("\n").split("\t")
        assert (name, value) == (r.name, r.value), text
        if reply == "excluded":
            assert not evidence.startswith("{") and m34.refutes(r.unknowns, r.rows(), evidence), f"{name}: the derivation fails"
        elif reply == "point":
            assert m34.holds(r, m34.ast.literal_eval(evidence)), f"{name}: the point fails"
        lines, uses = map(int, size.split(",")) if size != "-" else (0, 0)
        runs.append(Run(reply, int(rounds), int(steps), int(facts), int(micros), lines, uses, evidence))
    return runs


def median(read_: Callable[[Path, list[Any]], list[Any]], where: Path, name: str, asked: list[Any]) -> list[Any]:
    """The three runs of a finder agree in all but the time, and their median time is taken."""
    first, *others = (read_(where / f"{name}.{k}", asked) for k in (1, 2, 3))
    found = []
    for x, *ys in zip(first, *others, strict=True):
        assert all(y._replace(micros=x.micros) == x for y in ys), f"{name}: the runs differ"
        found.append(x._replace(micros=sorted([x.micros, *(y.micros for y in ys)])[1]))
    return found


def spread(xs: list[int]) -> str:
    xs = sorted(xs)
    return f"median {xs[len(xs) // 2]}, 95% {xs[len(xs) * 95 // 100]}, most {xs[-1]}, all {sum(xs)}" if xs else "none"


def main() -> None:
    where = Path(sys.argv[1])
    gained: list[str] = []
    for title, files in GROUPS.items():
        fates: Counter[tuple[str, str]] = Counter()
        counts = {run: Counter[str]() for run in ("tree", *RUNS)}
        steps: dict[str, list[int]] = {run: [] for run in ("tree", *RUNS)}
        times: dict[str, list[int]] = {run: [] for run in ("tree", *RUNS)}
        both: list[tuple[str, Any, Run, Run]] = []
        differ, left, all_ = [], [], 0
        for name in files:
            asked = m34.requests(where / f"{name}.in")
            all_ += len(asked)
            tree = median(m34.read, where, f"{name}.tree", asked)
            runs = {run: median(read, where, f"{name}.{run}", asked) for run in RUNS}
            for i, r in enumerate(asked):
                here = {run: runs[run][i] for run in RUNS}
                replies = {tree[i].reply, *(run.reply for run in here.values())}
                assert not {"excluded", "point"} <= replies, f"{r.name}: a contradiction"
                if here["none"].reply != "stopped":
                    assert {run.evidence for run in here.values()} == {tree[i].evidence}, f"{r.name}: step M30's answer changed"
                    continue
                fates[tree[i].reply, here["both"].reply] += 1
                counts["tree"][tree[i].reply] += 1
                steps["tree"].append(tree[i].pivots)
                times["tree"].append(tree[i].micros)
                for run, x in here.items():
                    counts[run][x.reply if x.reply != "stopped" else f"stopped: {x.evidence}"] += 1
                    steps[run].append(x.steps)
                    times[run].append(x.micros)
                best = next((here[run] for run in ("both", "more") if here[run].reply == "excluded"), None)
                if best:
                    gained.append(f"{r.name}\t{r.unknowns}\t{r.guards}\t{best.evidence}\n")
                if tree[i].reply == "excluded" and here["more"].reply == "excluded":
                    both.append((r.name, tree[i], here["both"], here["more"]))
                if (tree[i].reply == "excluded") != (here["both"].reply == "excluded"):
                    differ.append(f"{r.name}: tree {tree[i].reply} {tree[i].size}; both {here['both'].reply} {here['both'].lines}, more {here['more'].reply} "
                                  f"{here['more'].lines} lines with {here['more'].facts} facts; pairs {here['pairs'].reply}")
                assert tree[i].reply != "excluded" or here["more"].reply == "excluded", f"{r.name}: only a tree"
                if {tree[i].reply, here["more"].reply} == {"stopped"}:
                    left.append(r)
        print(f"\n== {title}: {all_} requests, step M30 leaves {sum(fates.values())} open")
        for run in counts:
            print(f"  {run}:", dict(sorted(counts[run].items())))
            print("    simplex steps:", spread(steps[run]))
            print("    microseconds:", spread(times[run]))
        print("  tree and both:", {f"{a}, {b}": c for (a, b), c in sorted(fates.items())})
        print("  excluded by a tree and by `more`:", len(both))
        sizes: list[tuple[str, int, Callable[[Run], int]]] = [("lines", 2, lambda x: x.lines), ("rows named", 3, lambda x: x.uses)]
        for word, tree_part, own in sizes:
            print(f"    {word}: tree", spread([int(t.size.split(',')[tree_part]) for _, t, _, _ in both]) + "; straight", spread([own(m) for *_, m in both]))
        print("    simplex steps: tree", spread([t.pivots for _, t, _, _ in both]) + "; straight", spread([m.steps for *_, m in both]))
        print("    microseconds: tree", spread([t.micros for _, t, _, _ in both]) + "; straight", spread([m.micros for *_, m in both]))
        if title != "new draws":
            for request, t, b, m in both:
                print(f"    {request}: tree {t.size} (splits, depth, lines, rows named), {t.pivots} steps; both {b.reply} {b.lines},{b.uses}, {b.rounds} rounds, "
                      f"{b.facts} facts, {b.steps} steps")
        print("  only one of tree and both excludes:", *(f"\n    {d}" for d in differ))
        if "--z3" in sys.argv:
            said = [(m34.ask(r), r.name) for r in left]
            print("  open in all runs, by Z3:", dict(Counter(s for s, _ in said)), *(n for s, n in said if s != "sat"))
        else:
            print("  open in all runs:", len(left))
    text = "".join(gained)
    if "--write" in sys.argv:
        GAINED.write_text(text)
    assert GAINED.read_text() == text, "the runs differ from gained.tsv"
    print(f"\ngained.tsv: {len(gained)} derivations, all accepted without Lean")


if __name__ == "__main__":
    main()
