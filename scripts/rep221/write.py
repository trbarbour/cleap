#!/usr/bin/env python3
"""Step REP221: the choice, its faces, and the certificates, as the module Cleap/Tests/REP221Data.lean.

    python3 scripts/rep221/write.py SEARCH > Cleap/Tests/REP221Data.lean     SEARCH: the program scripts/rep221/search.rs

Needs python-sat. The fields are 0 to 6, in the order of their pairs. A table without 1 and one without 2 are given, and four absent lists
with the fields LISTS. Nothing in Lean relies on this program: it only finds the certificates and the tables that Lean checks.
"""
import subprocess
import sys
import tempfile
from collections.abc import Iterable, Iterator
from itertools import combinations, permutations
from pathlib import Path

from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical153

sys.dont_write_bytecode = True
sys.path[:0] = [str(Path(__file__).resolve().parents[1] / "rep196"), str(Path(__file__).resolve().parents[1] / "rep74")]
import check  # noqa: E402
import look  # noqa: E402

WAY = 20  # the number in look.ways()
LISTS = ("01246", "01256", "0125", "12345")
NAMES = str.maketrans("0gh1234", "0123456")  # step REP196's names, and those along the pairs
SIX = "012345"
WORDS: list[str] = []


def fill(w: str) -> None:
    """All words over six fields, in the order of their numbers in Lean."""
    WORDS.append(w)
    for x in SIX:
        if x not in w:
            fill(w + x)


fill("")
NUMBER = {w: n for n, w in enumerate(WORDS)}
SIDES = tuple(frozenset(w.translate(NAMES) for w in t) for t in look.ways()[WAY])


def lower(a: str, w: str) -> str:
    """The word with the names that the fields have without `a`."""
    return "".join(str(int(x) - (x > a)) for x in w)


def higher(a: str, w: str) -> str:
    return "".join(str(int(x) + (x >= a)) for x in w)


def known(a: str) -> list[str]:
    """The tails without a, and without 1 or 2, with the names of that face."""
    return sorted({lower(a, w) for t in SIDES for w in t if a not in w}, key=lambda w: (len(w), w))


def tables(a: str, lists: Iterable[str], given: str = "12", last: str = "") -> Iterator[tuple[tuple[str, ...], list[str]]]:
    """Tables for the face without a that lack just these lists, each in some order, and these orders. The tails without a field of `given`
    are known. `last`: the order of the last list, if it is known too."""
    var = {w: i + 1 for i, w in enumerate(WORDS)}
    top = len(WORDS)
    hard: list[list[int]] = [[var[""]]]
    orders = []
    for fs in lists:
        o = {}
        for p in permutations(fs):
            top += 1
            o["".join(p)] = top
            hard.append([-top, -var["".join(p)]])
        hard += [list(o.values())] + [[-x, -y] for x, y in combinations(o.values(), 2)]
        orders.append(o)
    have = set(known(a))
    hard += [[var[w] if w in have else -var[w]] for w in WORDS if any(x not in higher(a, w) for x in given)]
    if last:
        hard.append([orders[-1][last]])
    for x in SIX:
        for u in WORDS:
            if x in u:
                continue
            serve = [u[:i] + x + u[i:] for i in range(len(u) + 1)] + [u]
            lits = [var[w] for w in serve] + [-o[w] for o in orders for w in serve if w in o]
            want = 1 + len(lits) - len(serve)
            if len(lits) == want:
                hard += [[y] for y in lits]
                continue
            c = CardEnc.equals(lits=lits, bound=want, top_id=top, encoding=EncType.seqcounter)
            top = max(top, c.nv)
            hard += c.clauses
    with Cadical153(bootstrap_with=hard) as s:
        while s.solve():
            m = s.get_model()
            found = tuple(next(w for w, v in o.items() if m[v - 1] > 0) for o in orders)
            yield found, [w for w in WORDS if m[var[w] - 1] > 0]
            s.add_clause([-o[w] for o, w in zip(orders, found)])


def bits(table: Iterable[str]) -> str:
    return hex(sum(1 << NUMBER[w] for w in table))


def search(program: str, a: str, lines: list[tuple[str, ...]]) -> list[list[int] | None]:
    """The shortest certificate for each line, if there is no table."""
    with tempfile.NamedTemporaryFile("w") as f:
        f.write(" ".join(w or "-" for w in known(a)))
        f.flush()
        best: list[list[int] | None] = [None] * len(lines)
        for half in ("10", "20", "50", "100", "200"):
            out = subprocess.run([program, half, f.name], input="\n".join(map(" ".join, lines)) + "\n", capture_output=True, text=True, check=True)
            answers = {tuple(k.split()): v for k, _, v in (s.partition(":") for s in out.stdout.splitlines())}
            for i, line in enumerate(lines):
                v = answers[line].split() if line in answers else None
                if v is not None and all(x.isdigit() for x in v):
                    c = [int(x) for x in v]
                    if best[i] is None or len(c) < len(best[i]):
                        best[i] = c
    return best


def word(w: str) -> str:
    return "[" + ", ".join(w) + "]"


def packed(c: list[int]) -> str:
    assert 0 not in c
    return "[" + ", ".join(hex(sum(d << 11 * k for k, d in enumerate(c[j:j + 20]))) for j in range(0, len(c), 20)) + "]"


def main() -> None:
    p_, q_ = "0125", "12345"
    first = [("".join(q),) for q in permutations(q_)]
    one = search(sys.argv[1], "0", [(lower("0", q),) for q, in first])
    left = [q for (q,), c in zip(first, one) if c is None]
    second = [("".join(p), q) for q in left for p in permutations(p_)]
    two = search(sys.argv[1], "6", second)
    assert all(c is not None for c in two)
    sys.stderr.write(f"without 0: {len(one) - len(left)} orders, {sum(len(c) for c in one if c)} steps; left {left}\n"
                     f"without 6: {len(two)} orders, {sum(len(c) for c in two if c)} steps\n")
    print("""import Cleap.Tests.REP192Search

/-!
# Cleap.Tests.REP221Data: certificates and tables for one choice (step REP221)

doc/trace/REP221.md; results in doc/reports/REPORT-REP221.md. `scripts/rep221/write.py` wrote this module, and nothing relies on that:
`Cleap.Tests.REP221Whole` checks all of it. A certificate is a list of demands, twenty in one number (step REP192's `unpack`).
A table is a number with a bit for each word.
-/

namespace Cleap.Tests.REP221

open Cleap.Trace.Obs.FieldsEnv
open Absent (Word)
""")
    for a in "06":
        print(f"/-- The known tails without `{a}`, by their numbers. -/\ndef tails{a} : List Nat := [" +
              ", ".join(str(NUMBER[w]) for w in known(a)) + "]\n")
    print("/-- The orders of the list `1, 2, 3, 4, 5` that can't be, and why: without `0`. -/\ndef first : List (Word × List Nat) := [")
    print(",\n".join(f"  ({word(q)}, {packed(c)})" for (q,), c in zip(first, one) if c is not None) + "]\n")
    print("/-- The other two with each order of `0, 1, 2, 5`: without `6`. -/\ndef second : List ((Word × Word) × List Nat) := [")
    print(",\n".join(f"  (({word(p)}, {word(q)}), {packed(c)})" for (p, q), c in zip(second, two) if c is not None) + "]\n")
    print("/-- **A table for each face** but those without `1` and without `2`: the field that is left out, orders of the lists"
          " without it, and the table. -/\ndef faces : List (Nat × List Word × Nat) := [")
    print(",\n".join(f"  ({a}, [{', '.join(word(higher(a, w)) for w in o)}], {bits(t)})" for a in "03456"
                     for o, t in [next(tables(a, [lower(a, r) for r in LISTS if a not in r]))]) + "]\n")
    print("/-- If the tails without `2` are not used, or those without `1`, then one order of `1, 2, 3, 4, 5` is good for both faces.\n"
          "The other field, the table without `0`, the orders, and the table without `6`. -/\n"
          "def loose : List (Nat × Nat × List Word × Nat) := [")
    six = list(tables("6", [p_, q_]))
    found = [(g, t, o, u) for g in "12" for o, u in six for _, t in [next(tables("0", ["01234"], g, lower("0", o[1])), ("", None))] if t]
    print(",\n".join(f"  ({g}, {bits(t)},\n    [{', '.join(map(word, o))}], {bits(u)})" for g, t, o, u in found) +
          "]\n\nend Cleap.Tests.REP221")


if __name__ == "__main__":
    main()
