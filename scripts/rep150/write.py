"""Lean modules from the certificates of search.rs (step REP150). Nothing trusts this program: the kernel checks what it writes.

    python3 scripts/rep150/write.py DIRECTORY

For each line `012,034` of the search the shortest of its certificates in DIRECTORY is taken. They go to Cleap/Tests/REP150One.lean to REP150Five.lean.
"""
import collections
import pathlib
import sys

NAMES = ["One", "Two", "Three", "Four", "Five"]
STEPS = 12000  # of one theorem: the kernel needs memory for each
BITS = 13  # of one number


def load(path):
    turns, lessons = [], []
    for line in path.read_text().splitlines():
        if line.startswith("turn"):
            turns.append(line.split()[1:])
        elif "|" in line:
            words, steps = line.split("|")
            lessons.append(([int(x) for x in words.split()], [int(x) for x in steps.split()]))
    return turns, lessons


def cost(lessons):
    return sum(len(steps) + len(words) // 2 for words, steps in lessons)


def groups(items, size):
    """Cuts the items into groups of at most STEPS, but at least one item."""
    out, n = [[]], 0
    for x in items:
        if out[-1] and n + size(x) > STEPS:
            out.append([])
            n = 0
        out[-1].append(x)
        n += size(x)
    return out


def numbers(lists):
    """The lists with 0 after each, as `Reuse.read` reads them."""
    flat = [x for l in lists for x in [*l, 0]]
    assert all(0 <= x < 1 << BITS for x in flat) and all(0 not in l for l in lists)
    big = []
    for i in range(0, len(flat), 36):
        n = 1
        for x in flat[i:i + 36]:
            n = n << BITS | x
        big.append(hex(n))
    return f"read {BITS} [\n  " + ",\n  ".join(big) + "]"


def row(items):
    return "[" + ", ".join(items) + "]"


def main():
    found = collections.defaultdict(list)
    for path in sorted(pathlib.Path(sys.argv[1]).glob("*.txt")):
        turns, lessons = load(path)
        found[path.name.split(".")[0].split(",")[1]].append((cost(lessons), turns, lessons))
    best = {k: min(v, key=lambda x: x[0]) for k, v in found.items()}
    total, before = sum(c for c, _, _ in best.values()), 0
    modules = [[] for _ in NAMES]
    for k in sorted(best, key=lambda k: (len(k), k)):
        modules[min(len(NAMES) - 1, int((before + best[k][0] / 2) * len(NAMES) / total))].append(k)
        before += best[k][0]
    print("numbers:", sum(len(s) for _, _, ls in best.values() for _, s in ls), "words:",
          sum(len(w) for _, _, ls in best.values() for w, _ in ls))
    for i, (name, lists) in enumerate(zip(NAMES, modules)):
        out = [f"""import Cleap.Tests.REP150{NAMES[i - 1] if i else 'Data'}

/-!
# Cleap.Tests.REP150{name}: certificates for one list of three fields, part {i + 1} of {len(NAMES)} (step REP150)

doc/TASK-LEAN-AFTER-1314.md. From `scripts/rep150/search.rs`; nothing relies on how they were found. The course `c034` is for the
absent lists `0, 1, 2` and `0, 3, 4`, and so on: `l` has its lessons, `s` the certificates. **`no034`**: there is no such table.
The modules import each other in a row, so that only one of them is built at a time: each needs about 5 GB.
-/

namespace Cleap.Tests.REP150

open Cleap.Trace.Obs.FieldsEnv Reuse Open.Learn

set_option Elab.async false
set_option maxRecDepth 100000
"""]
        todo, parts = [], {}
        for k in lists:
            _, turns, lessons = best[k]
            cut = groups(lessons, lambda x: cost([x]))
            parts[k] = len(cut)
            out.append(f"/-! ## `0, 1, 2` and `{', '.join(k)}` -/\n")
            for j, part in enumerate(cut):
                out.append(f"def l{k}_{j} : List Nat := {numbers([w for w, _ in part])}\n")
                out.append(f"def s{k}_{j} : List Nat := {numbers([s for _, s in part])}\n")
                todo.append((k, j, cost(part)))
            ts = ["[]"] + [row(f"({a}, {b})" for a, b in t) for t in turns]
            ls, ss = (row(f"{x}{k}_{j}" for j in range(len(cut))) for x in "ls")
            out.append(f"def c{k} : Course := ⟨[[0, 1, 2], {row(k)}], {row(ts)},\n  {ls}, {ss}⟩\n")
        out.append("/-! ## The kernel runs them, some at a time -/\n")
        proof = {}
        for g, group in enumerate(groups(todo, lambda x: x[2])):
            claims = " ∧\n    ".join(f"right c{k} {j} = true" for k, j, _ in group)
            out.append(f"theorem done{name}{g} : {claims} := by decide +kernel\n")
            for n, (k, j, _) in enumerate(group):
                proof[k, j] = f"done{name}{g}" + ".2" * n + (".1" if n + 1 < len(group) else "")
        for k in lists:
            cases = "".join(f"  | {j}, _ => {proof[k, j]}\n" for j in range(parts[k]))
            out.append(f"theorem no{k} : ∀ ws, ¬ Lacks ws [[0, 1, 2], {row(k)}] (List.range 6) :=\n"
                       f"  refuted (C := c{k}) (by decide +kernel) fun i hi => match i, hi with\n{cases}"
                       f"  | _ + {parts[k]}, h => absurd h (Nat.not_lt_of_le (Nat.le_add_left {parts[k]} _))\n")
        out.append("end Cleap.Tests.REP150\n")
        pathlib.Path(f"Cleap/Tests/REP150{name}.lean").write_text("\n".join(out))
        print(name, len(lists), "lists")


if __name__ == "__main__":
    main()
