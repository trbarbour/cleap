#!/usr/bin/env python3
"""Step M124: the answers that dividing loses with 1,000 steps and 1,000 divisors, and what each plan says there.

    lost.py DIR OLD... -- NEW..."""
import sys
from collections import Counter
from pathlib import Path

PLANS = ("shared", "quarter", "half", "extra")


def main() -> None:
    where, sets = Path(sys.argv[1]), sys.argv[2:]
    cut = sets.index("--")
    for title, names in (("old", sets[:cut]), ("new", sets[cut + 1:])):
        found: Counter[str] = Counter()
        lost = []
        for name in names:
            runs: dict[str, dict[str, list[str]]] = {}
            for text in (where / f"{name}.1000.1000").open():
                request, way, *rest = text.rstrip("\n").split("\t")
                runs.setdefault(request, {})[way] = rest
            for request, by in runs.items():
                if by["scan"][0] != "stopped" and by["divided"][0] == "stopped":
                    lost.append(request)
                    said = {p: by[p][0] for p in PLANS}
                    found.update(p for p in PLANS if said[p] != "stopped")
                    print(f"  {request}: {by['scan'][0]} with {by['scan'][1]} steps and {by['scan'][2]} divisors; divided used {by['divided'][1]} and {by['divided'][2]}, {by['divided'][6]}; "
                          f"missing from {', '.join(p for p in PLANS if said[p] == 'stopped') or 'no plan'}")
        print(f"  {title}: {len(lost)} lost by dividing; there again with {dict(found)}")


if __name__ == "__main__":
    main()
