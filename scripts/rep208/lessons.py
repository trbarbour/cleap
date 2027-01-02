#!/usr/bin/env python3
"""Step REP208: writes the lessons about the largest group, Cleap/Tests/REP208Lessons{A,B,C}.lean.

    g++ -O2 -o /tmp/plan208 scripts/rep208/plan.cpp
    lake env lean scripts/rep186/tables.lean | python3 scripts/rep208/lessons.py /tmp/plan208      # two minutes

For each choice of names and faces of the five classes, and each of the two fields without a face, it takes the table without this field.
What the five faces say of it, with its two absent lists, is a lesson. For each choice the cheaper lesson with a plan is kept. The kernel
checks every plan, so nothing relies on this program.
"""
import subprocess
import sys
import textwrap
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from common import Faces, faced, rows  # noqa: E402
from counts import words  # noqa: E402  (step REP186's, which `common` finds)

GROUP = [(3, 3, 7, 13, 13, 14, 15), (3, 3, 13, 13, 13, 14, 15), (3, 5, 7, 11, 14, 14, 15), (3, 5, 11, 11, 14, 14, 15), (3, 5, 11, 14, 14, 14, 15)]
FILES = {"A": GROUP[:3], "B": GROUP[3:4], "C": GROUP[4:]}
LIMITS = 30, 200, 800  # steps that a part may have before its lists are cut


def lower(b, x):
    return x if x < b else x - 1


def lift(b, x):
    return x if x < b else x + 1


SIX = {w: i for i, w in enumerate(words(6))}
FIVE = [w for w in words(6) if 5 not in w]


def lessons(faces, c):
    """For each choice of names and faces its two lessons."""
    for p, known, chosen in faces.choices(c):
        r, two = rows(p), []
        for b in (b for b in range(7) if not faced(p[b])):
            given = []
            for a, i in sorted(chosen.items()):
                table, place = faces.faces[a][i][1], lower(b, a)
                given.append((place, sum(1 << e for e, v in enumerate(FIVE) if tuple(lift(b, lift(place, x)) for x in v) in table)))
            lists = sorted((tuple(lower(b, x) for x in known.get(j) or [x for x in range(7) if r[j] >> x & 1]), j in known)
                           for j in range(4) if not r[j] >> b & 1)
            two.append((tuple(given), tuple(lists)))
        yield two


def plans(program, some):
    """The cheapest plan for each lesson that has one: its cost, parts, steps and text."""
    text = ""
    for i, (given, lists) in enumerate(some):
        has = sorted({SIX[tuple(lift(place, x) for x in v)] for place, n in given for e, v in enumerate(FIVE) if n >> e & 1})
        text += " ".join(map(str, [i, len(has), *has, *(("" if order else "?") + "".join(map(str, w)) for w, order in lists)])) + "\n"
    best = {}
    for limit in LIMITS:
        for line in subprocess.run([program, str(limit)], input=text, capture_output=True, text=True, check=True).stdout.splitlines():
            i, parts, steps, *plan = line.split(None, 3)
            if int(parts) > 0:
                best[some[int(i)]] = min(best.get(some[int(i)], (1 << 60,)), (20 * int(parts) + int(steps), int(parts), int(steps), plan[0]))
    return best


def wrap(text, width=146):
    return textwrap.fill(text, width, initial_indent="  ", subsequent_indent="  ", break_on_hyphens=False)


def lean(n, lesson, best):
    given, lists = lesson
    _, parts, steps, plan = best
    says = "one part" if parts == 1 else f"{parts} parts"
    numbers = ",\n".join(f"  ({place}, 0x{k:x})" for place, k in given)
    sides = ", ".join(f"⟨[{', '.join(map(str, w))}], {'true' if order else 'false'}⟩" for w, order in lists)
    return f"""def lesson{n} : Lesson := ⟨[
{numbers}],
  {sides}⟩

/-- In {says}, with {steps:,} step{'s' * (steps != 1)}. -/
def plan{n} : Plan :=
{wrap(plan)}

theorem holds{n} : lesson{n}.Holds := Lesson.ends_sound (t := plan{n}) (by decide +kernel)
"""


HEAD = """import Cleap.Tests.REP208Check

/-!
# Cleap.Tests.REP208Lessons{0}: lessons about tables without one field (step REP208)

doc/trace/REP208.md; results in doc/reports/REPORT-REP208.md. scripts/rep208/lessons.py wrote this file, and nothing relies on that. Each
lesson has the numbers of the words that five faces give, and two absent lists. A plan refutes it, as step REP208's `Plan` says.
-/

namespace Cleap.Tests.REP208

open Cleap.Trace.Obs.FieldsEnv.Open.Sets

set_option Elab.async false
set_option maxRecDepth 100000

"""


def main():
    faces = Faces(sys.stdin.readlines())
    pairs = {c: list(lessons(faces, c)) for c in GROUP}
    some = list(dict.fromkeys(x for c in GROUP for two in pairs[c] for x in two))
    best = plans(sys.argv[1], some)
    number = {}
    for name, cs in FILES.items():
        text = HEAD.format(name)
        for c in cs:
            used = sorted({min((x for x in two if x in best), key=lambda x: (best[x], x)) for two in pairs[c]}, key=some.index)
            for x in sorted(used, key=lambda x: best[x], reverse=True):  # only those that are needed
                if all(any(y != x and y in used for y in two) for two in pairs[c]):
                    used.remove(x)
            new = [x for x in used if x not in number]
            for x in new:
                number[x] = len(number)
                text += lean(number[x], x, best[x]) + "\n"
            mine = ", ".join(f"lesson{number[x]}" for x in used)
            text += f"/-- The lessons for the class `{', '.join(map(str, c))}`: {len(pairs[c])} choices of names and faces. -/\n"
            text += f"def lessons{GROUP.index(c)} : List Lesson := [\n{wrap(mine)}]\n\n"
            proof = "List.forall_mem_nil _"
            for x in reversed(used):
                proof = f"List.forall_mem_cons.mpr ⟨holds{number[x]}, {proof}⟩"
            text += f"theorem taught{GROUP.index(c)} : ∀ l ∈ lessons{GROUP.index(c)}, l.Holds :=\n{wrap(proof)}\n\n"
        (HERE.parent.parent / f"Cleap/Tests/REP208Lessons{name}.lean").write_text(text + "end Cleap.Tests.REP208\n")
    print(len(some), "lessons,", len(best), "with a plan,", len(number), "used,", sum(best[x][2] for x in number), "steps")


if __name__ == "__main__":
    main()
