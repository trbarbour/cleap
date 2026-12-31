#!/usr/bin/env python3
"""Step REP198: how many tails a list for seven fields has at least, if three of its six-field faces are tight. Without Lean.

    python3 scripts/rep198/bounds.py all [WORKERS]   the bound of each of the 85 arrangements (4 workers: 10 minutes, 4 GB)
    python3 scripts/rep198/bounds.py lean            writes Cleap/Tests/REP198Weights.lean (half a minute)

Both need highspy. The arrangements are those of step REP120, up to names and direction, from its program. Letters are fields.

The 799 tails of the three faces are there. The linear program has a row for each demand that these don't serve and a variable for
each of the 8,742 tails with all three missing fields. Another tail isn't needed: it asks for one demand at most that is still open,
since the face without its missing field serves the others. The dual weights are rounded down to whole numbers, and after that
everything is checked in whole numbers: no tail outside of the 799, of whatever fields, carries more than CAP. So the bound doesn't
rely on the linear program. A bound of the program is not a proof that so few tails are enough.
"""
import sys
from itertools import combinations, permutations
from multiprocessing import Pool
from pathlib import Path

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(ROOT / "scripts/rep120"))
import kinds  # noqa: E402

FIELDS = kinds.ALL
CAP = 0xFFFF
LEAN = [1, 5, 0, 3, 2, 4]  # the place in kinds.TABLES of each table of Lean's list (step REP184)
KIND = ((2, 5), (3, 0), (4, 3))  # the arrangement for Lean: missing fields with the tables of Lean's list
TAILS = ["".join(t) for n in range(8) for t in permutations(FIELDS, n)]
Demand = tuple[str, str]


def asks(tail: str) -> list[Demand]:
    return [(m, tail.replace(m, "")) for m in FIELDS]


def program(rows: list[list[int]], columns: int) -> list[float]:
    import highspy
    import numpy as np
    h = highspy.Highs()
    for option, value in {"output_flag": False, "solver": "ipm", "run_crossover": "off", "threads": 1}.items():
        h.setOptionValue(option, value)
    p = highspy.HighsLp()
    p.num_col_, p.num_row_ = columns, len(rows)
    p.col_cost_, p.col_lower_, p.col_upper_ = np.ones(columns), np.zeros(columns), np.full(columns, np.inf)
    p.row_lower_, p.row_upper_ = np.ones(len(rows)), np.full(len(rows), np.inf)
    p.a_matrix_.format_ = highspy.MatrixFormat.kRowwise
    p.a_matrix_.start_ = np.cumsum([0] + [len(r) for r in rows])
    p.a_matrix_.index_ = np.array([j for r in rows for j in r])
    p.a_matrix_.value_ = np.ones(sum(map(len, rows)))
    h.passModel(p)
    h.run()
    assert h.getModelStatus() == highspy.HighsModelStatus.kOptimal, h.getModelStatus()
    return list(h.getSolution().row_dual)


def weigh(fixed: frozenset[str], missing: str, cap: int) -> dict[Demand, int]:
    """Whole weights for the demands that `fixed` leaves. No other tail carries more than `cap`."""
    assert len(fixed) == 799 and len(missing) == 3
    free = [w for w in TAILS if all(m in w for m in missing)]
    assert not fixed & set(free)
    served = {d for w in fixed for d in asks(w)}
    place: dict[Demand, int] = {}
    rows: list[list[int]] = []
    for j, w in enumerate(free):
        for d in asks(w):
            if d not in served:
                if d not in place:
                    place[d] = len(rows)
                    rows.append([])
                rows[place[d]].append(j)
    assert len(free) == 8742 and len(rows) == 8106 == len({d for w in TAILS for d in asks(w)} - served)
    big = 1 << 40
    raw = [max(0, int(big * v)) for v in program(rows, len(free))]
    top = max(sum(raw[place[d]] for d in asks(w) if d in place) for w in free)
    weights = {d: raw[i] * cap // max(top, big) for d, i in place.items()}
    assert all(sum(weights.get(d, 0) for d in asks(w)) <= (0 if w in fixed else cap) for w in TAILS)
    return weights


def places(words: frozenset[str], missing: str) -> str:
    """The faces of an arrangement: a missing field, the number of its table in Lean's list and the order of its fields."""
    out = []
    for m in missing:
        face = frozenset(w for w in words if m not in w)
        rest = FIELDS.replace(m, "")
        out.append(next(f"{m}:{b}:{''.join(p)}" for b in range(6) for p in permutations(rest)
                        if kinds.named(kinds.TABLES[LEAN[b]], "".join(p)) == face))
    return " ".join(out)


def job(a: tuple[bool, str, tuple[str, ...]]) -> tuple[int, bool, str]:
    linear, missing, words = a
    unit = 1 << 30
    total = sum(weigh(frozenset(words), missing, unit).values())
    return 799 * 1000 + total * 1000 // unit, linear, places(frozenset(words), missing)


def every(workers: int) -> None:
    found: dict[tuple[tuple[str, ...], str], bool] = {}
    for c in kinds.choices():
        words = frozenset().union(*c.values())
        found.setdefault(kinds.canon(words, "".join(c), True)[0], kinds.linear(words))
    assert (len(found), sum(found.values())) == (85, 59)
    done = []
    with Pool(workers) as pool:
        for r in pool.imap_unordered(job, sorted((lin, m, w) for (w, m), lin in found.items())):
            done.append(r)
    done.sort()
    for milli, linear, faces in done:
        print(f"{milli / 1000:.3f}  {'one order' if linear else 'a cycle  '}  {faces}")
    for linear in (True, False):
        of = [m for m, lin, _ in done if lin == linear]
        print(f"{'one order' if linear else 'a cycle'}: {len(of)}, from {min(of) / 1000} to {max(of) / 1000}, "
              f"{sum(m > 1961000 for m in of)} need more than 1,961 tails")


def lean() -> None:
    faces = {m: kinds.FACES[m, LEAN[b]] for m, b in KIND}
    for (m, f), (n, g) in combinations(faces.items(), 2):
        assert kinds.without(f, str(n)) == kinds.without(g, str(m))
    missing = "".join(str(m) for m in faces)
    weights = weigh(frozenset().union(*faces.values()), missing, CAP)
    total = sum(weights.values())
    print(f"{KIND}: {total} / {CAP} = {total / CAP:.3f}, at least {799 - (-total // CAP)} tails")
    row = [weights.get((w[0], w[1:]), 0) if w else 0 for w in sorted(TAILS)]
    row += [0] * (-len(row) % 28)
    # the walk counts the weight of a demand at the tail that is the demand without its field
    sums = [sum(v for (_, u), v in weights.items() if u[:1] == x) for x in FIELDS]
    root = sum(v for (_, u), v in weights.items() if not u)
    lines = ",\n  ".join("0x1" + "".join(format(v, "04x") for v in row[i:i + 28]) for i in range(0, len(row), 28))
    parts = "\n\n".join(
        f"theorem part{x} : part cap (trie weights) kept {x} [{', '.join(FIELDS[:x][::-1])}] "
        f"[{', '.join(FIELDS[x + 1:])}] = {sums[x]} + 1 := by\n  decide +kernel" for x in range(7))
    (ROOT / "Cleap/Tests/REP198Weights.lean").write_text(f"""import Cleap.Tests.REP184Kept

/-!
# Cleap.Tests.REP198Weights: weights for the demands that three tight faces leave (step REP198)

doc/TASK-LEAN-AFTER-1570.md (#1635), "REP198"; results in doc/reports/REPORT-REP198.md. Written by
`scripts/rep198/bounds.py lean`, and nothing relies on how that found the weights. No tail carries more than {CAP}, and
the tails of `kept` carry nothing. One theorem is about the empty tail, seven about those that begin with a field.

* `kind`: the arrangement, three missing fields with their tables. `kept`: its 799 tails.
-/

namespace Cleap.Tests.REP198

open Cleap.Tests.REP163 (cap)
open Cleap.Tests.REP184 (trie front part)

set_option Elab.async false
set_option maxRecDepth 100000

/-- The arrangement: the fields 2, 3 and 4 are missing in one face each. The second number is that of its table. -/
def kind : Cleap.Trace.Obs.FieldsEnv.Absent.Kind := [{", ".join(map(str, KIND))}]

/-- The tails of the three faces. -/
def kept : List (List Nat) := REP94.words [] kind

/-- The weights in rows of 28, in the order of the words `m :: u`. -/
def weights : List Nat := [
  {lines}]

theorem root : front cap (trie weights) kept = {root} + 1 := by decide +kernel

{parts}

end Cleap.Tests.REP198
""")


if __name__ == "__main__":
    if sys.argv[1:2] == ["lean"]:
        lean()
    elif sys.argv[1:2] == ["all"]:
        every(int(sys.argv[2]) if len(sys.argv) > 2 else 4)
    else:
        sys.exit(__doc__)
