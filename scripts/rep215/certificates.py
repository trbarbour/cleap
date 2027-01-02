#!/usr/bin/env python3
"""Step REP215: which three absent lists need a certificate, and the certificates as modules Cleap/Tests/REP215Search*.lean.

    python3 scripts/rep215/certificates.py --lines > LINES       three lists in a line, one line for each class
    python3 scripts/rep215/certificates.py FILE ...              FILE: what scripts/rep203/search.rs prints for LINES

It uses the names, the turns and the numbers of scripts/rep203/write.py. For each class the shortest certificate is
taken. A theorem has at most MOST steps, or one certificate. Nothing in Lean relies on this program.
"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "rep203"))
from write import choices, classes, data, renamed, turns, word  # noqa: E402

SHAPES = {"A": (4, 3, 3, 3, 3, 3, 3), "B": (3, 3, 4, 3, 1, 1, 1)}      # field 0 omitted, field 3 omitted
MOST = 20000
# Here a demand needs four words, which the search of step REP203 doesn't count. Its field and its tail:
CROWDED = {("0123", "012", "012"): ("3", "012"), ("0123", "013", "013"): ("2", "013")}


def main():
    if sys.argv[1:] == ["--lines"]:
        for sh in SHAPES.values():
            for t in classes(sh)[0]:
                print(*t)
        return
    given = {}
    for path in sys.argv[1:]:
        for line in open(path):
            lists, answer = line.split(":")
            assert "table" not in answer, lists
            t, c = tuple(lists.split()), [int(d) for d in answer.split()]
            if t not in given or len(c) < len(given[t]):
                given[t] = renamed(t, c)
    for i, (name, sh) in enumerate(SHAPES.items()):
        jobs = []
        for t in classes(sh)[0]:
            best = min((u for u in turns(t, sh) if u in given), key=lambda u: (len(given[u]), u))
            jobs.append((best, given[best]))
        print(f"{name} {sh}: {len(list(choices(sh)))} choices, {len(jobs)} classes, {sum(len(c) for t, c in jobs if t not in CROWDED):,} steps")
        emit(name, sh, jobs)


def emit(name, sh, jobs):
    bins = []
    direct = [t for t, _ in jobs if t in CROWDED]
    for j in sorted((j for j in jobs if j[0] not in CROWDED), key=lambda j: -len(j[1])):
        b = next((b for b in bins if sum(len(c) for _, c in b) + len(j[1]) <= MOST), None)
        if b is None:
            bins.append([j])
        else:
            b.append(j)
    out = f"""{"import Cleap.Bridge.REP215Named" + chr(10) if direct else ""}import Cleap.Tests.REP203Check

/-!
# Cleap.Tests.REP215Search{name}: certificates for three absent lists (step REP215)

doc/trace/REP215.md; results in doc/reports/REPORT-REP215.md. `scripts/rep203/search.rs` found them,
`scripts/rep215/certificates.py` wrote this module, and nothing relies on that. The shape is {", ".join(map(str, sh))}.
-/

namespace Cleap.Tests.REP215

set_option Elab.async false
set_option maxRecDepth 100000

open Cleap.Trace.Obs.FieldsEnv
open REP192 (unpack)
open REP203 (Case lists right right_sound)

"""
    for k, b in enumerate(bins):
        for t, c in b:
            out += data(f"c{name}{t[1]}_{t[2]}", c)
        out += f"/-- {sum(len(c) for _, c in b):,} steps. -/\ndef part{name}{k} : List Case := [\n  " + ",\n  ".join(
            f"({word(t[1])}, {word(t[2])}, c{name}{t[1]}_{t[2]})" for t, _ in b) + "]\n\n"
        out += (f"theorem right{name}{k} : ∀ k ∈ part{name}{k}.map lists, Three.Refuted {sh[0]} k.1 k.2 :=\n"
                "  right_sound (by decide) (by decide +kernel)\n\n")
    for t in direct:
        x, u = CROWDED[t]
        out += (f"theorem direct{name}{t[1]} : Three.Refuted {sh[0]} {word(t[1])} {word(t[2])} :=\n"
                f"  Cleap.Trace.Obs.FieldsEnv.REP215.crowded_sound (x := {x}) (u := {word(u)}) (by decide +kernel)\n\n")
    parts = " ++ ".join(f"part{name}{k}" for k in range(len(bins)))
    some = "[" + ", ".join(f"({word(t[1])}, {word(t[2])})" for t in direct) + "] ++ " if direct else ""
    out += f"/-- The second and the third lists that are refuted. -/\ndef kinds{name} : List (Absent.Word × Absent.Word) :=\n  {some}({parts}).map lists\n\n"
    out += f"theorem refuted{name} : ∀ k ∈ kinds{name}, Three.Refuted {sh[0]} k.1 k.2 := fun k h => by\n  unfold kinds{name} at h\n"
    for t in direct:
        out += f"  rcases List.mem_cons.mp h with rfl | h\n  · exact direct{name}{t[1]}\n"
    out += f"  have h : k ∈ ({parts}).map lists := h\n" if direct else ""
    out += "  repeat rw [List.map_append] at h\n"
    for k in range(len(bins) - 1, 0, -1):
        out += f"  rcases List.mem_append.mp h with h | h\n  rotate_left\n  · exact right{name}{k} k h\n"
    out += f"  exact right{name}0 k h\n\nend Cleap.Tests.REP215\n"
    open(f"Cleap/Tests/REP215Search{name}.lean", "w").write(out)


if __name__ == "__main__":
    main()
