#!/usr/bin/env python3
"""Step M88: checks the runs of `m88` without Lean and compares copies with shared rows.

    summary.py DIR

`scripts/m26/join.py` works out each translated derivation again, on the original rows."""
import sys
from collections import Counter
from pathlib import Path
from statistics import median
from typing import Any, NamedTuple

from cases import load

m46: Any = load("m46", "summary")

SETS = ("known", "fresh", "wide", "m45", "thousands", "doubled", "doubled1000")


class Case(NamedTuple):
    links: int
    uses: int
    rows: int
    last: int
    direct: str
    copied: int
    shared: int
    digits0: int
    digitsChain: int
    digitsLast: int
    digitsNew: int
    grown: int
    textCopied: str
    textShared: str


class Times(NamedTuple):
    find: float
    makeCopied: float
    checkCopied: float
    makeShared: float
    checkShared: float

    @property
    def copied(self) -> float:
        return self.makeCopied + self.checkCopied

    @property
    def shared(self) -> float:
        return self.makeShared + self.checkShared


TEXT = {"direct", "textCopied", "textShared"}


def read(path: Path) -> dict[str, tuple[str, Case | None, Times | None]]:
    head, *lines = path.read_text().splitlines()
    names = head.split("\t")
    out: dict[str, tuple[str, Case | None, Times | None]] = {}
    for text in lines:
        cells = dict(zip(names, text.split("\t")))
        if cells["reply"] == "case":
            values: dict[str, Any] = {k: v if k in TEXT else int(v) for k, v in cells.items() if k not in ("name", "reply")}
            out[cells["name"]] = ("case", Case(**{k: values[k] for k in Case._fields}), Times(**{k: values[k] for k in Times._fields}))
        else:
            out[cells["name"]] = (cells["reply"], None, None)
    return out


def spread(xs: list[int]) -> str:
    return f"{sum(xs)} in all, median {median(xs):g}, most {max(xs)}"


def main() -> None:
    where = Path(sys.argv[1])
    for name in SETS:
        asked = m46.requests(where / f"{'doubled' if name == 'doubled1000' else name}.in")
        runs = [read(where / f"{name}.{k}") for k in (1, 2, 3)]
        cases: list[Case] = []
        times: list[Times] = []
        for r in asked:
            key = r.name.split(" ")[0]
            replies = [run[key] for run in runs]
            assert len({(a, b) for a, b, _ in replies}) == 1, key
            _, case, _ = replies[0]
            if case is None:
                continue
            for text in {case.textCopied, case.textShared}:
                assert m46.derived((r.unknowns, r.rows), text), key
            cases.append(case)
            times.append(Times(*(median(xs) for xs in zip(*(t for _, _, t in replies if t)))))
        print(f"\n== {name}: {len(asked)} requests, {dict(sorted(Counter(a for a, _, _ in runs[0].values()).items()))}")
        print("  links:", dict(sorted(Counter(c.links for c in cases).items())), " uses:", dict(sorted(Counter(c.uses for c in cases).items())))
        print("  lines of the last derivation:", spread([c.last for c in cases]))
        print("  lines with copies:", spread([c.copied for c in cases]))
        print("  lines with shared rows:", spread([c.shared for c in cases]))
        print(f"  sharing: fewer lines in {sum(c.shared < c.copied for c in cases)} cases, more in {sum(c.shared > c.copied for c in cases)}")
        both = [(int(c.direct), c.shared) for c in cases if c.direct.isdigit()]
        print(f"  finder on the original rows: excludes {len(both)} of {len(cases)} cases, {sum(a for a, _ in both)} lines against {sum(b for _, b in both)} with shared rows; "
              f"the translated one is shorter in {sum(b < a for a, b in both)} and longer in {sum(b > a for a, b in both)}")
        print("  digits, original / chain / last / new:", " / ".join(str(max(xs)) for xs in zip(*((c.digits0, c.digitsChain, c.digitsLast, c.digitsNew) for c in cases))),
              f" the bound is at most {max(c.grown - c.digitsChain for c in cases)} digits above the chain")
        ms = {k: sum(getattr(t, k) for t in times) / 1e6 for k in Times._fields + ("copied", "shared")}
        print("  ms:", ", ".join(f"{k} {v:.2f}" for k, v in ms.items()))
        print(f"  sharing is slower in {sum(t.shared > t.copied for t in times)} of {len(times)} cases, by {sum(max(0, t.shared - t.copied) for t in times) / 1e6:.2f} ms, "
              f"and quicker by {sum(max(0, t.copied - t.shared) for t in times) / 1e6:.2f} ms")
        if name.startswith("doubled"):
            for c, t in zip(cases, times, strict=True):
                print(f"    {c.links} links, {c.rows} rows: {c.copied} lines with copies, {c.shared} shared, {t.copied / 1e3:.0f} and {t.shared / 1e3:.0f} us")


if __name__ == "__main__":
    main()
