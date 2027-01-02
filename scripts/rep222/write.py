#!/usr/bin/env python3
"""Step REP222: writes lessons about tables without one field, Cleap/Tests/REP222Lessons*.lean, and measures what a class costs.

    g++ -O2 -o /tmp/plan222 scripts/rep222/plan.cpp
    lake env lean scripts/rep186/tables.lean > /tmp/tables.txt
    python3 scripts/rep222/write.py /tmp/plan222 < /tmp/tables.txt                       # writes the files, 10 s
    python3 scripts/rep222/write.py /tmp/plan222 --cost 1,3,3,13,13,14,14 < /tmp/tables.txt      # only measures, seconds to minutes

For each choice of names and faces of a class, and each field without a face, it takes the table without this field. What the faces say of
it, with its absent lists, is a lesson. For each choice the cheapest lesson with a plan is kept. The kernel checks every plan, so nothing
relies on this program. It is step REP208's lessons.py, for fields that any number of lists lack.
"""
import subprocess
import sys
import textwrap
from multiprocessing import Pool
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "rep208"))
from common import Faces, classes, faced, rows  # noqa: E402
from counts import words  # noqa: E402  (step REP186's, which `common` finds)

FILES = {
    "A": [(0, 1, 7, 11, 13, 14, 14), (0, 3, 3, 13, 13, 14, 14), (1, 6, 6, 11, 11, 13, 13), (1, 1, 7, 11, 14, 14, 14), (3, 5, 11, 11, 13, 13, 14)],  # no common field
    "B": [(1, 1, 6, 10, 13, 14, 15), (3, 3, 7, 12, 12, 13, 15), (3, 5, 7, 10, 12, 14, 15), (1, 1, 7, 11, 14, 14, 15)],
    "C": [(1, 3, 7, 13, 14, 14, 15), (1, 3, 13, 13, 14, 14, 15), (1, 3, 13, 14, 14, 14, 15), (1, 6, 7, 11, 13, 14, 15)]}
LIMITS = 30, 200, 800  # steps that a part may have before its lists are cut
SIX = {w: i for i, w in enumerate(words(6))}
FIVE = [w for w in words(6) if 5 not in w]


def lower(b, x):
    return x if x < b else x - 1


def lift(b, x):
    return x if x < b else x + 1


def lessons(faces, c):
    """For each choice of names and faces its lessons, one for each field without a face."""
    for p, known, chosen in faces.choices(c):
        r, some = rows(p), []
        for b in (b for b in range(7) if not faced(p[b])):
            given = []
            for a, i in sorted(chosen.items()):
                table, place = faces.faces[a][i][1], lower(b, a)
                given.append((place, sum(1 << e for e, v in enumerate(FIVE) if tuple(lift(b, lift(place, x)) for x in v) in table)))
            lists = sorted((tuple(lower(b, x) for x in known.get(j) or [x for x in range(7) if r[j] >> x & 1]), j in known)
                           for j in range(4) if not r[j] >> b & 1)
            some.append((tuple(given), tuple(lists)))
        yield some


def plans(program, some, limits=LIMITS):
    """The cheapest plan for each lesson that has one: its cost, parts, steps and text."""
    text = ""
    for i, (given, lists) in enumerate(some):
        has = sorted({SIX[tuple(lift(place, x) for x in v)] for place, n in given for e, v in enumerate(FIVE) if n >> e & 1})
        sides = (("" if order else "?") + "".join(map(str, w)) for w, order in lists)
        text += " ".join(map(str, [i, len(has), *has, len(lists), *sides])) + "\n"
    best = {}
    for limit in limits:
        for line in subprocess.run([program, str(limit)], input=text, capture_output=True, text=True, check=True).stdout.splitlines():
            i, parts, steps, *plan = line.split(None, 3)
            if int(parts) > 0:
                best[some[int(i)]] = min(best.get(some[int(i)], (1 << 60,)), (20 * int(parts) + int(steps), int(parts), int(steps), plan[0]))
    return best


def chosen_of(job):
    """The choices of a class, their best lessons without those that aren't needed, and how many choices have none."""
    program, faces, c = job
    pairs = list(lessons(faces, c))
    some = list(dict.fromkeys(x for two in pairs for x in two))
    best = plans(program, some)
    pairs = [[x for x in two if x in best] for two in pairs]
    open_ = sum(not two for two in pairs)
    used = sorted({min(two, key=lambda x: (best[x], x)) for two in pairs if two}, key=some.index)
    for x in sorted(used, key=lambda x: best[x], reverse=True):
        if all(any(y != x and y in used for y in two) for two in pairs if two):
            used.remove(x)
    return c, len(pairs), open_, used, {x: best[x] for x in used}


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
  [{sides}]⟩

/-- In {says}, with {steps:,} step{'s' * (steps != 1)}. -/
def plan{n} : Plan :=
{wrap(plan)}

theorem holds{n} : lesson{n}.Holds := Lesson.ends_sound (t := plan{n}) (by decide +kernel)
"""


HEAD = """import Cleap.Tests.REP222{1}

/-!
# Cleap.Tests.REP222Lessons{0}: lessons about tables without one field (step REP222)

doc/trace/REP222.md; results in doc/reports/REPORT-REP222.md. scripts/rep222/write.py wrote this file, and nothing relies on that. Each
lesson has the numbers of the words that the faces give, and the absent lists. A plan refutes it, as step REP222's `Plan` says.
-/

namespace Cleap.Tests.REP222

open Cleap.Trace.Obs.FieldsEnv.Open.Sets.Many

set_option Elab.async false
set_option maxRecDepth 100000

"""


def main():
    program, lines = sys.argv[1], sys.stdin.readlines()
    faces = Faces(lines)
    if "--cost" in sys.argv:
        size = classes(lines)[1]
        cs = [tuple(map(int, c.split(","))) for c in sys.argv[sys.argv.index("--cost") + 1:]]
        print("class, patterns, choices, choices left, lessons, parts, steps")
        with Pool() as pool:
            for c, n, left, used, best in pool.imap_unordered(chosen_of, [(program, faces, c) for c in cs]):
                print(c, size[c], n, left, len(used), sum(best[x][1] for x in used), sum(best[x][2] for x in used), flush=True)
        return
    number, group, last = {}, [c for cs in FILES.values() for c in cs], "Check"
    for name, cs in FILES.items():
        text, last = HEAD.format(name, last), f"Lessons{name}"  # a file can use the lessons of those before
        for c in cs:
            _, n, left, used, best = chosen_of((program, faces, c))
            assert not left, c
            for x in used:
                if x not in number:
                    number[x] = len(number)
                    text += lean(number[x], x, best[x]) + "\n"
            mine = ", ".join(f"lesson{number[x]}" for x in used)
            text += f"/-- The lessons for the class `{', '.join(map(str, c))}`: {n} choices of names and faces. -/\n"
            text += f"def lessons{group.index(c)} : List Lesson := [\n{wrap(mine)}]\n\n"
            proof = "List.forall_mem_nil _"
            for x in reversed(used):
                proof = f"List.forall_mem_cons.mpr ⟨holds{number[x]}, {proof}⟩"
            text += f"theorem taught{group.index(c)} : ∀ l ∈ lessons{group.index(c)}, l.Holds :=\n{wrap(proof)}\n\n"
        (HERE.parent.parent / f"Cleap/Tests/REP222Lessons{name}.lean").write_text(text + "end Cleap.Tests.REP222\n")
    print(len(number), "lessons")


if __name__ == "__main__":
    main()
