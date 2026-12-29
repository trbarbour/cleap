"""Lean modules from the certificates of scripts/rep150/search.rs (step REP152). Nothing trusts this program: the kernel checks
what it writes.

    python3 scripts/rep152/write.py DIRECTORY

For each list the shortest of its certificates in DIRECTORY is taken. They go to Cleap/Tests/REP152One.lean to REP152Four.lean.
"""
import collections
import pathlib
import sys

sys.path.insert(0, str(pathlib.Path(__file__).parent.parent / "rep150"))
from write import cost, groups, load, numbers, row  # noqa: E402

NAMES = ["One", "Two", "Three", "Four"]


def tables_first(lessons):
    """The tables that were found, and the lessons with their steps, as if the tables had been the first lessons."""
    tables = [i for i, (_, steps) in enumerate(lessons) if not steps]
    others = [i for i, (_, steps) in enumerate(lessons) if steps]
    place = {i: n for n, i in enumerate(tables + others)}
    move = lambda s: 2 * place[s // 2] + 1 if s % 2 else s
    return [1 | sum(1 << w for w in lessons[i][0]) for i in tables], [(lessons[i][0], [move(s) for s in lessons[i][1]]) for i in others]


def main():
    found = collections.defaultdict(list)
    for path in sorted(pathlib.Path(sys.argv[1]).glob("*.txt")):
        _, lessons = load(path)
        found[path.name.split(".")[0]].append((cost(lessons), lessons))
    best = {k: tables_first(min(v, key=lambda x: x[0])[1]) for k, v in found.items()}
    size = {k: cost(ls) for k, (_, ls) in best.items()}
    total, before = sum(size.values()), 0
    modules = [[] for _ in NAMES]
    for k in sorted(best, key=lambda k: (len(k), k)):
        modules[min(len(NAMES) - 1, int((before + size[k] / 2) * len(NAMES) / total))].append(k)
        before += size[k]
    print("lists:", len(best), "tables:", sum(len(t) for t, _ in best.values()), "numbers:",
          sum(len(s) for _, ls in best.values() for _, s in ls), "words:", sum(len(w) for _, ls in best.values() for w, _ in ls))
    for i, (name, lists) in enumerate(zip(NAMES, modules)):
        out = [f"""import Cleap.Tests.REP152{NAMES[i - 1] if i else 'Data'}

/-!
# Cleap.Tests.REP152{name}: certificates for the tables that lack one list, part {i + 1} of {len(NAMES)} (step REP152)

doc/TASK-LEAN-AFTER-1314.md. From `scripts/rep150/search.rs` by `scripts/rep152/write.py`; nothing relies on how they were found. For
the absent list `3, 2, 1, 0`, and so on: `t3210` has the tables, with a bit for the number of each word, `l` the lessons, and `s` their
certificates. **`of3210`**: there are no other tables. The modules import each other in a row, so that only one of them is built at a
time: each needs about 5 GB.
-/

namespace Cleap.Tests.REP152

open Cleap.Trace.Obs.FieldsEnv Reuse Open.Learn
open REP150 (S₆ right)

set_option Elab.async false
set_option maxRecDepth 100000
"""]
        todo, parts = [], {}
        for k in lists:
            tables, lessons = best[k]
            cut = groups(lessons, lambda x: cost([x]))
            parts[k] = len(cut)
            out.append(f"/-! ## `{', '.join(k)}` -/\n")
            out.append(f"def t{k} : List Nat := [\n  " + ",\n  ".join(hex(t) for t in tables) + "]\n")
            for j, part in enumerate(cut):
                out.append(f"def l{k}_{j} : List Nat := {numbers([w for w, _ in part])}\n")
                out.append(f"def s{k}_{j} : List Nat := {numbers([s for _, s in part])}\n")
                todo.append((k, j, cost(part)))
            ls, ss = (row(f"{x}{k}_{j}" for j in range(len(cut))) for x in "ls")
            out.append(f"def c{k} : Course := course {row(k)} t{k}\n  {ls}\n  {ss}\n")
        out.append("/-! ## The kernel runs them, some at a time -/\n")
        proof = {}
        for g, group in enumerate(groups(todo, lambda x: x[2])):
            claims = " ∧\n    ".join(f"right c{k} {j + 1} = true" for k, j, _ in group)
            out.append(f"theorem done{name}{g} : {claims} := by decide +kernel\n")
            for n, (k, j, _) in enumerate(group):
                proof[k, j] = f"done{name}{g}" + ".2" * n + (".1" if n + 1 < len(group) else "")
        for k in lists:
            cases = "".join(f"  | {j + 1}, _, _ => {proof[k, j]}\n" for j in range(parts[k]))
            ls = row(f"l{k}_{j}" for j in range(parts[k]))
            out.append(f"theorem of{k} : Only {row(k)} t{k} :=\n"
                       f"  among (parts := {ls}) (by decide +kernel) fun i h₁ h => match i, h₁, h with\n{cases}"
                       f"  | _ + {parts[k] + 1}, _, h => absurd h (Nat.not_lt_of_le (Nat.le_add_left {parts[k] + 1} _))\n")
        out.append("end Cleap.Tests.REP152\n")
        pathlib.Path(f"Cleap/Tests/REP152{name}.lean").write_text("\n".join(out))
        print(name, len(lists), "lists")


main()
