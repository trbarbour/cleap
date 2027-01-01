#!/usr/bin/env python3
"""Step REP203: which faces with three absent lists of the eleven classes need the known tails, and which don't. A search outside Lean.

Needs python-sat.

    python3 scripts/rep203/ledger.py      # two minutes

The classes are those of step REP196's look.py without the two that Lean excluded there. Take away a field that just three lists lack. The
solver looks for a table of six fields that lacks just these three, in any orders, and nothing else is given. Step REP196's search gives it
the tails without 5 or without 6 too, from the 54 ways to put two tight faces together. Nothing in Lean relies on this.
"""
import sys
import time
from itertools import permutations
from multiprocessing import Pool
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "rep196"))
import look  # noqa: E402

PROVED = {"156 256 356 456", "0156 256 356 456"}


def faces(text):
    """The faces with three lists: the field, and the lists with the names 0 to 3, g and h."""
    for x in look.FIVE:
        lists = [w.replace("5", "g").replace("6", "h") for w in text.split() if x not in w]
        if len(lists) == 3:
            others = look.FIVE.replace(x, "")
            yield x, min(tuple(sorted("".join(sorted(w.translate(str.maketrans(others, "".join(p))))) for w in lists))
                         for p in permutations("0123"))


def run(lists):
    start = time.time()
    return lists, look.possible("0123gh", lists, None), time.time() - start


def main():
    classes = {text: dict(faces(text)) for text in look.HARD if text not in PROVED}
    assert len(classes) == 11
    with Pool() as pool:
        known = {ls: (ok, t) for ls, ok, t in pool.imap_unordered(run, sorted({ls for fs in classes.values() for ls in fs.values()}))}
    for ls, (ok, t) in sorted(known.items()):
        print(f"{' '.join(ls)}: {'a table' if ok else 'no table'}, {t:.1f} s")
    for text, fs in classes.items():
        out = "".join(x for x, ls in fs.items() if not known[ls][0])
        print(f"{text}: {f'excluded without {out[0]}' if out else 'needs the tight faces'}")


if __name__ == "__main__":
    main()
