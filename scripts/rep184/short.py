#!/usr/bin/env python3
"""Step REP184: seven fields, one short spare word of four fields, and three tight faces.

The pairs of the tails put the fields in the order 0 to 6. The short word has four neighbours backwards: 4321 or 3210. The two other
places are mirror images. Three of its fields have a tight face, which is one of step REP74's six tables with the fields in their order.

  short.py --cases            what each search leaves, for each letter whose demand is filled (needs rustc, two minutes)
  short.py --certificates     writes Cleap/Tests/REP184{Mid,End,Last,Pairs}.lean (needs rustc, half a minute)
  short.py --weights          writes Cleap/Tests/REP184Weights.lean (needs scipy, half a minute)

Nothing in Lean relies on this program. The tables of six fields come from step REP74's program.
"""

import argparse
import subprocess
import sys
import tempfile
from collections.abc import Iterable
from functools import cache
from itertools import combinations, permutations
from pathlib import Path

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(ROOT / "scripts/rep74"))
import check  # noqa: E402

SEVEN, SIX = "0123456", "012345"
LEAN = [1, 5, 0, 3, 2, 4]  # the place in Lean's list of each table of step REP74's program
CAP = 0xFFFF
Table = frozenset[str]


def without(field: str, word: str) -> str:
    return word.replace(field, "")


def words(fields: str) -> list[str]:
    """All tails in the order of their numbers in Lean."""
    return sorted("".join(p) for size in range(len(fields) + 1) for p in permutations(fields, size))


@cache
def normal() -> list[Table]:
    return check.normal_tables(6)


@cache
def face(x: str, b: int) -> Table:
    """The tails without `x`, if they are the table `b` of Lean's list."""
    rename = dict(zip("abcdef", without(x, SEVEN)))
    return frozenset("".join(rename[c] for c in w) for w in normal()[LEAN[b]])


def low(tails: Iterable[str]) -> Table:
    """The tails without the last field."""
    return frozenset(w for w in tails if "6" not in w)


SURE = frozenset({""} | {x + y for x, y in combinations(SIX, 2)} | {z + y + x for x, y, z in combinations(SIX, 3)})


# --- the searches on the face without the last field ---

# The searches: the name in Lean, the short word, and its tight faces with their tables.
SEARCHES: dict[str, tuple[str, list[tuple[str, int]]]] = {
    "mid1": ("4321", [("1", 2)]),
    "mid2a": ("4321", [("2", 2)]),
    "mid2b": ("4321", [("2", 0)]),
    "mid2c": ("4321", [("2", 1)]),
    "end0a": ("3210", [("0", 0)]),
    "end0b": ("3210", [("0", 1)]),
    "end13": ("3210", [("1", 2), ("3", 0)]),
    "last": ("3210", [("0", 2)]),
}


# --- the certificates ---

HEAD = """import Cleap.Bridge.REP184Forced
import Cleap.Tests.REP184{after}

/-!
# Cleap.Tests.REP184{file}: {title} (step REP184)

doc/TASK-LEAN-AFTER-1508.md (#1570), "REP184"; results in doc/reports/REPORT-REP184.md. Written by
`scripts/rep184/short.py --certificates`, and nothing relies on how that found the certificates. Each theorem is about
tails for the fields 0 to 5 beside the spare tail `{short}`, for one way to put two tails where it stands without the
field 1.{note}

{items}
-/

namespace Cleap.Tests.REP184

open Cleap.Trace.Obs.FieldsEnv.Quiet (Share whole thirds)
open Cleap.Tests.REP110 (S₆ cut)
open Cleap.Trace.Obs.FieldsEnv.Reuse

set_option Elab.async false
set_option maxRecDepth 100000
"""

# Each file needs 4 to 5 GB. `Last` imports `End` so that a build checks at most two of them side by side.
NOTE = " Nothing here uses the certificates of `REP184End`. The import keeps two checks of 5 GB each\nfrom running side by side."

FILES = {
    "Mid": ("the short word 4321", ["mid1", "mid2a", "mid2b", "mid2c"]),
    "End": ("the short word 3210", ["end13", "end0a", "end0b"]),
    "Last": ("the one table beside 3210", ["last"]),
}


def pack(numbers: list[int]) -> str:
    size = 36
    rows = [numbers[i : i + size] for i in range(0, len(numbers), size)]
    return ",\n  ".join("0x1" + "".join(format(n, "03x") for n in row) for row in rows)


def lean(word: str) -> str:
    return "[" + ", ".join(word) + "]"


@cache
def program() -> Path:
    path = Path(tempfile.mkdtemp()) / "certificate"
    subprocess.run(["rustc", "-O", "-o", path, ROOT / "scripts/rep184/certificate.rs"], check=True)
    return path


@cache
def certified(name: str, fill: str = "1") -> tuple[list[list[int]], list[Table]]:
    """A certificate for each start, and the tables that are left. The demand of the short word for `fill` has its tails at the start."""
    short, faces = SEARCHES[name]
    given = "\n".join(sorted(SURE | low(w for x, b in faces for w in face(x, b))))
    out = subprocess.run([program(), short, fill], input=given, capture_output=True, text=True, check=True).stdout.splitlines()
    walks = [[int(n) for n in line.split()] for line in out if not line.startswith(".")]
    return walks, [frozenset(w[1:] for w in line[1:].split()) for line in out if line.startswith(".")]


def cases() -> None:
    for name in SEARCHES:
        for fill in SIX:
            walks, tables = certified(name, fill)
            print(f"{name}, letter {fill}: {[len(w) for w in walks]} steps, {len(tables)} tables", flush=True)


def more() -> list[str]:
    """The tails of the one table that aren't among the given ones."""
    [table] = certified("last")[1]
    return sorted(table - low(face("0", 2)))


def certificates() -> None:
    for file, (title, names) in FILES.items():
        items, body = [], []
        for name in names:
            short, faces = SEARCHES[name]
            walks, tables = certified(name)
            assert len(walks) == 3 and len(tables) == (name == "last")
            where = " and ".join(f"table {b} without the field {x}" for x, b in faces)
            items.append(f"* `{name}`: with {where} there is " + ("one table, with `more`." if tables else "no table."))
            kept = "none"
            if tables:
                codes = [int("0" + "".join(str(int(c) + 1) for c in reversed(w)), 8) for w in more()]
                rows = [codes[i : i + 16] for i in range(0, len(codes), 16)]
                text = ",\n  ".join("0x1" + "".join(format(n, "06x") for n in row) for row in rows)
                body.append(
                    f"/-- The {len(codes)} other tails of that table. A tail is a number with the digits 1 to 6 for its fields,"
                    f"\nto base 8, the first field last. -/\ndef more : List (List Nat) := (read 24 [\n  {text}]).map (spell 6)\n"
                )
                kept = "(some more)"
            parts = [[*w, 0] for w in walks]
            split = sum(map(len, parts)) > 1000
            shares = ["₁", "₂", "₃"] if split else [""]
            if not split:
                parts = [[n for p in parts for n in p]]
            base = " ++ ".join(f"low {x} {b}" for x, b in faces)
            for x, numbers in zip(shares, parts):
                body.append(f"def {name}Certs{x} : List Nat := read 12 [\n  {pack(numbers)}]\n")
            cut = " ".join(f"(cut {name}Certs{x} [])" for x in shares)
            body.append(f"def {name}Shares : List Share := {'thirds' if split else 'whole'} {cut}\n")
            for i, x in enumerate(shares):
                share = f"({name}Shares.getD {i} ⟨id, []⟩)"
                body.append(f"theorem {name}{x} : check {lean(short)} ({base}) {kept} {share} = true := by\n  decide +kernel\n")
        text = HEAD.format(file=file, title=title, short=SEARCHES[names[0]][0], items="\n".join(items), after="End" if file == "Last" else "Faces", note=NOTE if file == "Last" else "")
        (ROOT / f"Cleap/Tests/REP184{file}.lean").write_text(text + "\n" + "\n".join(body) + "\nend Cleap.Tests.REP184\n")
    pairs()


# --- tables that don't fit together ---


def clash(x: str, a: Iterable[str], y: str, b: Iterable[str]) -> tuple[str, str, str, str] | None:
    """Two tails, one of each list, that serve one demand of a tight face without `x` or `y`: this field, the letter and the tails."""
    for t in (x, y):
        for m in SEVEN:
            if m != t:
                left = {without(m, u): u for u in a if t not in u}
                for v in b:
                    if t not in v and left.get(without(m, v), v) != v:
                        return t, m, left[without(m, v)], v
    return None


def pairs() -> None:
    def rows(x: str, y: str, but: set[tuple[int, int]]) -> str:
        lines = []
        for b in range(6):
            for c in range(6):
                found = clash(x, sorted(face(x, b)), y, sorted(face(y, c)))
                if (b, c) in but:
                    continue
                assert found
                lines.append(f"  ({b}, {c}, ⟨{found[0]}, {found[1]}, {lean(found[2])}, {lean(found[3])}⟩)")
        return ",\n".join(lines)

    def last(y: str) -> str:
        known = more() + sorted(low(face("0", 2)))
        found = [(c, clash(y, sorted(face(y, c)), y, known)) for c in range(6) if c != 2]
        assert clash(y, sorted(face(y, 2)), y, known) is None
        return ",\n".join(f"  ({c}, 0, ⟨{f[0]}, {f[1]}, {lean(f[2])}, {lean(f[3])}⟩)" for c, f in found if f)

    text = f"""import Cleap.Tests.REP184Faces

/-!
# Cleap.Tests.REP184Pairs: tables that don't fit together (step REP184)

doc/TASK-LEAN-AFTER-1508.md (#1570), "REP184"; results in doc/reports/REPORT-REP184.md. Written by
`scripts/rep184/short.py --certificates`. An entry has the numbers of two tables and two tails, one of each. Both serve
one demand of a tight face, and that has room for one.

* `first`: the faces without 0 and 3. `outer`: without 1 and 3, all tables but 2 and 0. `inner`: without 1 and 4, all
  but table 2 for 1.
* `second`, `third`: the face without 1, or without 2, and the one table of `Cleap.Tests.REP184Last`.
-/

namespace Cleap.Tests.REP184

def first : List (Nat × Nat × Hint) := [
{rows("0", "3", set())}]

def outer : List (Nat × Nat × Hint) := [
{rows("1", "3", {(2, 0)})}]

def inner : List (Nat × Nat × Hint) := [
{rows("1", "4", {(2, c) for c in range(6)})}]

def second : List (Nat × Nat × Hint) := [
{last("1")}]

def third : List (Nat × Nat × Hint) := [
{last("2")}]

end Cleap.Tests.REP184
"""
    (ROOT / "Cleap/Tests/REP184Pairs.lean").write_text(text)


# --- the weights ---


def weights() -> None:
    import numpy
    from scipy.optimize import linprog
    from scipy.sparse import csr_matrix

    fixed = set(more()) | {w for x in "012" for w in face(x, 2)}
    tails = words(SEVEN)
    asks = {w: [(m, without(m, w)) for m in SEVEN] for w in tails}
    served = {d for w in fixed for d in asks[w]}
    free = [w for w in tails if w not in fixed]
    place = {d: i for i, d in enumerate(sorted({d for w in free for d in asks[w]} - served))}
    at = [(j, place[d]) for j, w in enumerate(free) for d in asks[w] if d in place]
    matrix = csr_matrix((numpy.ones(len(at)), tuple(zip(*at))), (len(free), len(place)))
    dual = linprog(-numpy.ones(len(place)), matrix, numpy.ones(len(free)), method="highs-ipm").x
    raw = [max(0, int((1 << 40) * v)) for v in dual]
    top = max(sum(raw[place[d]] for d in asks[w] if d in place) for w in free)
    found = {d: raw[i] * CAP // max(top, 1 << 40) for d, i in place.items()}
    assert all(sum(found.get(d, 0) for d in asks[w]) <= CAP for w in free)
    total = sum(found.values())
    least = len(fixed) + -(-total // CAP)
    print(f"{len(fixed)} tails, {len(place)} demands, weights {total} / {CAP} = {total / CAP:.3f}, at least {least} tails")
    sums = {x: 0 for x in ["", *SEVEN]}
    for (m, u), v in found.items():
        sums[u[:1]] += v
    numbers = [found.get((w[0], w[1:]), 0) if w else 0 for w in tails]
    numbers += [0] * (-len(numbers) % 28)
    lines = ["0x1" + "".join(format(v, "04x") for v in numbers[i : i + 28]) for i in range(0, len(numbers), 28)]
    parts = "\n\n".join(
        f"theorem part{x} : part cap (trie weights) kept {x} {lean(SEVEN[:int(x)][::-1])} {lean(SEVEN[int(x) + 1:])} = {sums[x]} + 1 := by\n"
        "  decide +kernel"
        for x in SEVEN
    )
    text = f"""import Cleap.Tests.REP184Kept

/-!
# Cleap.Tests.REP184Weights: weights for the demands that the three faces and the one table leave (step REP184)

doc/TASK-LEAN-AFTER-1508.md (#1570), "REP184"; results in doc/reports/REPORT-REP184.md. Written by
`scripts/rep184/short.py --weights`, and nothing relies on how that found the weights. No tail carries more than {CAP},
and the tails of `kept` carry nothing. One theorem is about the empty tail, seven about those that begin with a field.
-/

namespace Cleap.Tests.REP184

open Cleap.Tests.REP163 (cap)

set_option Elab.async false
set_option maxRecDepth 100000

/-- The weights in rows of 28, in the order of the words `m :: u`. -/
def weights : List Nat := [
  {(","+chr(10)+"  ").join(lines)}]

theorem root : front cap (trie weights) kept = {sums[""]} + 1 := by decide +kernel

{parts}

end Cleap.Tests.REP184
"""
    (ROOT / "Cleap/Tests/REP184Weights.lean").write_text(text)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    group = parser.add_mutually_exclusive_group(required=True)
    for what in ("cases", "certificates", "weights"):
        group.add_argument("--" + what, action="store_true")
    options = parser.parse_args()
    if options.cases:
        cases()
    if options.certificates:
        certificates()
    if options.weights:
        weights()


if __name__ == "__main__":
    main()
