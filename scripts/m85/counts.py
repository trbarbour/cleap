#!/usr/bin/env python3
"""Step M85: the calls in the compiled finders against the model, request by request.

    counts.py DIR RUN...

For each RUN the files DIR/RUN.model and DIR/RUN.WAY (output of `m85`) and the directory DIR/RUN.WAY.calls (written by callgrind, one file from each call of `mark` to
the next) are compared, for each WAY that is there. Expected is the model's bill for `m63` and `m75`, and its first part once more for `m51`."""
import re
import sys
from collections import Counter
from pathlib import Path

PRE = "lp_KicsLean_Cleap_Bridge_"
LOOP = "lp_KicsLean_List_mapTR_loop___at___00Cleap_Bridge_M30Bound_"
FIELDS = ("tables", "pivots", "cells", "points", "offers", "divisors", "replays", "lines")
CALLS = {
    "pivots": ("M30Bound_Tab_pivot",),
    "points": ("M30Bound_tryPoint",),
    "offers": ("M30Bound_State_add", "M51Retire_State_add"),
    "divisors": ("M46Allow_cut",),
    "replays": ("M23Round_check",),
    "lines": ("M23Round_wrong",),
}
# The C compiler puts `start` itself into step M30's rounds, so its loop over the facts is counted, which runs once in it. An entry is a call of the function in
# the loop over the equations.
INNER = {"tables": LOOP + "start_spec__0", "cells": LOOP + "Tab_pivot_spec__0___lam__0"}
Bill = tuple[int, ...]


def calls(path: Path, names: dict[str, str]) -> Counter[str]:
    """How often each function was called between two marks. A name is written out only once in all files of a run."""
    found: Counter[str] = Counter()
    called = ""
    for line in path.open():
        m = re.match(r"(c?)fn=\((\d+)\)(?: (.*))?", line)
        if m:
            if m[3]:
                names[m[2]] = m[3].strip()
            if m[1]:
                called = m[2]
        elif line.startswith("calls="):
            found[names[called]] += int(line[6:].split()[0])
    return found


def bill(found: Counter[str]) -> Bill:
    return tuple(found[INNER[f]] if f in INNER else sum(found[PRE + name] for name in CALLS[f]) for f in FIELDS)


def counted(directory: Path) -> list[Bill]:
    """`mark` comes before and after each search, so every second file is one search. The rest of the program is in the others."""
    files = sorted(directory.glob("calls.*"), key=lambda f: int(f.suffix[1:]))
    names: dict[str, str] = {}
    return [bill(calls(f, names)) for f in files][1::2]


def add(a: Bill, b: Bill) -> Bill:
    return tuple(x + y for x, y in zip(a, b, strict=True))


def read(text: str) -> Bill:
    return (0,) * len(FIELDS) if text == "-" else tuple(map(int, text.split(",")))


def main() -> None:
    out = Path(sys.argv[1])
    wrong = 0
    print("run\tway\trequests\tequal\treported steps\tcounted steps\tcounted, other than the model")
    for run in sys.argv[2:]:
        model = [line.rstrip("\n").split("\t") for line in (out / f"{run}.model").open()]
        kinds = Counter((m[4], m[2].split(" [")[0] if "point" in m[2] else re.sub(r" \d+", "", m[2]), m[5]) for m in model)
        for way in ("m63", "m75", "m51"):
            if not (out / f"{run}.{way}.calls").is_dir():
                continue
            asked = [line.rstrip("\n").split("\t") for line in (out / f"{run}.{way}").open()]
            seen = counted(out / f"{run}.{way}.calls")
            assert len(asked) == len(model) == len(seen), (run, way, len(asked), len(model), len(seen))
            equal, other, reported, made = 0, Counter[str](), 0, 0
            for m, a, s in zip(model, asked, seen, strict=True):
                assert m[0] == a[0] and m[2] == a[2] and m[4] == a[4], (run, way, m, a)
                first, second = read(m[6]), read(m[7])
                want = add(first, second)
                assert want[1] == int(m[3].split(",")[1]) == int(a[3].split(",")[1]), "reported steps"
                if way == "m51":
                    want = add(want, first)
                # Steps M75 and M51 make their divisors as a list, without a call for each.
                differ = [f for f, x, y in zip(FIELDS, want, s, strict=True) if x != y and not (f == "divisors" and way != "m63")]
                equal += not differ
                other.update(differ)
                reported += int(a[3].split(",")[1])
                made += s[1]
            wrong += len(asked) - equal
            print(f"{run}\t{way}\t{len(asked)}\t{equal}\t{reported}\t{made}\t{dict(other) or '-'}")
        for (part, reply, left), k in sorted(kinds.items()):
            print(f"  {k} ended in the {part} part: {reply}, divisors left out: {left}")
    sys.exit(1 if wrong else 0)


if __name__ == "__main__":
    main()
