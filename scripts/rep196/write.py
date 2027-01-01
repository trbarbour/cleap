#!/usr/bin/env python3
"""Step REP196: writes Cleap/Tests/REP196Data.lean from the certificates of step REP150's search. Nothing trusts this program.

    rustc -O -o /tmp/search150 scripts/rep150/search.rs
    mkdir /tmp/found
    python3 scripts/rep196/write.py --lines | /tmp/search150 20 100 /tmp/found a     # half a minute; also 40 200, 12 300, 80 100
    python3 scripts/rep196/write.py /tmp/found

The common fields of the three lists are 0 and 1, and their other fields are 2, 3 and 4. `--lines` gives one choice of the three orders
for each class: the lists can change places with their fields, 0 and 1 can, and all lists can be read backwards.
"""
import sys
from collections.abc import Callable
from itertools import combinations_with_replacement, permutations
from pathlib import Path

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(ROOT / "scripts/rep150"))
from write import cost, groups, load, numbers, row  # noqa: E402

OUT = ROOT / "Cleap/Tests/REP196Data.lean"
HEAD = """import Cleap.Tests.REP150Data

/-!
# Cleap.Tests.REP196Data: certificates for three absent lists with two common fields (step REP196)

doc/TASK-LEAN-AFTER-1570.md (#1635), "REP196". Written by `scripts/rep196/write.py` from what step REP150's search finds, and nothing
relies on how that was found. The common fields are 0 and 1, and the lists have 2, 3 and 4 besides. The course `c3` is for the fourth
choice of `kinds`, and so on. **`none_kind`**: no table for the fields 0 to 5 lacks just the three lists of one of `kinds`.
-/

namespace Cleap.Tests.REP196

open Cleap.Trace.Obs.FieldsEnv Reuse Open.Learn
open REP150 (S₆ right refuted)

set_option Elab.async false
set_option maxRecDepth 100000
"""
# If the three orders are the same, all six renamings of 2, 3 and 4 keep the lists. The search's file writes each renaming as exchanges
# only if it is its own inverse, so here they are in its order. The last exchange comes first.
SIX = [["34"], ["23"], ["23", "34"], ["34", "23"], ["24"]]


def classes() -> list[list[str]]:
    orders = ["".join(p) for p in permutations("01x")]
    exchange = str.maketrans("01", "10")
    turns: list[Callable[[str], str]] = [
        lambda w: w, lambda w: w.translate(exchange), lambda w: w[::-1], lambda w: w[::-1].translate(exchange)]
    least = {min(tuple(sorted(map(t, m))) for t in turns) for m in combinations_with_replacement(orders, 3)}
    return [[w.replace("x", str(2 + i)) for i, w in enumerate(m)] for m in sorted(least)]


def main() -> None:
    kinds = classes()
    if sys.argv[1] == "--lines":
        print("\n".join(map(",".join, kinds)))
        return
    out, todo, parts, steps = [HEAD], [], [], 0
    lean = [row(row(k) for k in kind) for kind in kinds]
    out.append("/-- The choices of the three orders. -/\ndef kinds : List (List Absent.Word) := [\n  " + ",\n  ".join(lean) + "]\n")
    for i, kind in enumerate(kinds):
        turns, lessons = min((load(p) for p in Path(sys.argv[1]).glob(",".join(kind) + ".*.txt")), key=lambda x: cost(x[1]))
        turns = SIX if len(turns) == 5 else turns
        assert all(len(t) == 1 for t in turns) or turns is SIX
        steps += sum(len(s) for _, s in lessons)
        cut = groups(lessons, lambda x: 3 * cost([x]))  # `groups` cuts at 12,000, so here at 4,000
        parts.append(len(cut))
        for j, part in enumerate(cut):
            out.append(f"def l{i}_{j} : List Nat := {numbers([w for w, _ in part])}\n")
            out.append(f"def s{i}_{j} : List Nat := {numbers([s for _, s in part])}\n")
            todo.append((i, j, cost(part)))
        ts = ["[]"] + [row(f"({a}, {b})" for a, b in t) for t in turns]
        ls, ss = (row(f"{x}{i}_{j}" for j in range(len(cut))) for x in "ls")
        out.append(f"def c{i} : Course := ⟨{lean[i]}, {row(ts)},\n  {ls}, {ss}⟩\n")
    out.append("/-! ## The kernel runs them, some at a time -/\n")
    proof = {}
    for g, group in enumerate(groups(todo, lambda x: 3 * x[2])):
        claims = " ∧\n    ".join(f"right c{i} {j} = true" for i, j, _ in group)
        out.append(f"theorem done{g} : {claims} := by decide +kernel\n")
        for n, (i, j, _) in enumerate(group):
            proof[i, j] = f"done{g}" + ".2" * n + (".1" if n + 1 < len(group) else "")
    for i in range(len(kinds)):
        cases = "".join(f"  | {j}, _ => {proof[i, j]}\n" for j in range(parts[i]))
        out.append(f"theorem no{i} : ∀ ws, ¬ Lacks ws {lean[i]} (List.range 6) :=\n"
                   f"  refuted (C := c{i}) (by decide +kernel) fun i hi => match i, hi with\n{cases}"
                   f"  | _ + {parts[i]}, h => absurd h (Nat.not_lt_of_le (Nat.le_add_left {parts[i]} _))\n")
    names = [f"no{i}" for i in range(len(kinds))] + ["nofun"]
    out.append("/-- **No table lacks just the three lists of one of the kinds.** -/\n"
               "theorem none_kind : ∀ k ∈ kinds, ∀ ws, ¬ Lacks ws k (List.range 6) := by\n"
               "  simp only [kinds, List.forall_mem_cons]\n  exact ⟨" + ", ".join(names) + "⟩\n")
    out.append("end Cleap.Tests.REP196\n")
    OUT.write_text("\n".join(out), encoding="utf-8")
    print(len(kinds), "kinds,", steps, "steps")


if __name__ == "__main__":
    main()
