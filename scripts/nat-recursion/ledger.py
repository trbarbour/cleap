#!/usr/bin/env python3
"""ledger.py OUT HERE: joins the verdicts of `run.sh judge` into two tables, and compares what is left with what is expected.

OUT/roots.tsv has every root: name, module, kind, the axioms on 4.36.0, on the release, on the frozen proofs with the
change, and after rebuilding, with the outcome of the last two. OUT/residue.tsv has the roots that go over their budget
in either arm. HERE/evidence/residue.tsv gives their owner and role by hand, and must name exactly those.
"""

from __future__ import annotations

import sys
from pathlib import Path
from typing import NamedTuple


class Row(NamedTuple):
    module: str
    kind: str
    outcome: str
    axioms: str
    baseline: str
    way: str


def table(path: Path) -> dict[str, Row]:
    out: dict[str, Row] = {}
    for line in path.read_text(encoding="utf-8").splitlines():
        name, module, kind, outcome, axioms, baseline, _made, _over, way = line.split("\t")
        if name in out:
            raise SystemExit(f"ledger: {name} is twice in {path}")
        out[name] = Row(module, kind, outcome, axioms, baseline, way)
    return out


def main(out: Path, here: Path) -> int:
    stock, frozen, rebuilt = (table(out / f"judged-{a}" / "verdict.tsv") for a in ("stock", "frozen", "rebuilt"))
    if stock.keys() != frozen.keys():
        raise SystemExit("ledger: the two runs over the release have different roots")
    lines = []
    for n in sorted(stock.keys() | rebuilt.keys()):
        s, f, r = stock.get(n), frozen.get(n), rebuilt.get(n)
        some = s or r
        assert some is not None
        lines.append("\t".join((n, some.module, some.kind, some.baseline, s.axioms if s else "absent",
                                f.axioms if f else "absent", r.axioms if r else "absent",
                                f.outcome if f else "-", r.outcome if r else "-")))
    (out / "roots.tsv").write_text("\n".join(lines) + "\n", encoding="utf-8")
    over = {n: ("frozen" if n not in rebuilt or "over" not in rebuilt[n].outcome else "both", frozen.get(n) or rebuilt[n])
            for n in sorted(frozen.keys() | rebuilt.keys())
            if any(n in t and "over" in t[n].outcome for t in (frozen, rebuilt))}
    (out / "residue.tsv").write_text(
        "".join(f"{n}\t{r.module}\t{r.kind}\t{where}\t{r.axioms}\t{r.way}\n" for n, (where, r) in over.items()),
        encoding="utf-8")
    known = {tuple(line.split("\t")[:2]) for line in (here / "evidence/residue.tsv").read_text().splitlines()
             if not line.startswith("#")}
    found = {(n, where) for n, (where, _) in over.items()}
    for n, where in sorted(found - known):
        print(f"not in the ledger: {n} ({where})")
    for n, where in sorted(known - found):
        print(f"in the ledger and not found: {n} ({where})")
    print(f"{len(lines)} roots, {len(found)} over their budget in the frozen proofs or after rebuilding, "
          f"{sum(w == 'both' for _, w in found)} in both")
    return 0 if found == known else 1


if __name__ == "__main__":
    raise SystemExit(main(Path(sys.argv[1]), Path(sys.argv[2])))
