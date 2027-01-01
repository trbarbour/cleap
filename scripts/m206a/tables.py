#!/usr/bin/env python3
"""Step M206A: the tables of the report, and the conditions of PROTOCOL.md.

    tables.py --pack DIR     packs run.sh's records into the files beside this program, and prints the tables
    tables.py                prints the tables from those

The files are as step M203's summary.py describes them. `now` in them is the command before, `again` the same a second time, `mixed` the public command, and `before` the command until step M203A."""
import shutil
import sys
from pathlib import Path
from typing import Final

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "m203"))
import summary as m203  # noqa: E402

HERE: Final = Path(__file__).resolve().parent
RUNS: Final = ("whole-long", "whole-new", "whole-dense", "whole-short", "wrong-long", "wrong-new")
NAMES: Final = {"now": "before", "again": "before, again", "mixed": "now", "before": "older"}


def read(name: str) -> m203.Values:
    """With the names of this step."""
    return {k: {NAMES[w]: runs for w, runs in r.items()} for k, r in m203.read(name).items()}


def ratio(rows: m203.Values, what: str, way: str) -> float:
    here = [r for (_, w), r in rows.items() if w == what]
    assert here, what
    return sum(m203.median(r[way]) for r in here) / sum(m203.median(r["before"]) for r in here)


def main() -> None:
    match sys.argv[1:]:
        case ["--pack", out]:
            for name in RUNS:
                (HERE / f"{name}.tsv").write_text(m203.packed((Path(out) / f"{name}.txt").read_text(encoding="utf-8").splitlines()), encoding="utf-8")
            shutil.copyfile(Path(out) / "limits-large.txt", HERE / "limits.tsv")
            shutil.copyfile(Path(out) / "answers.txt", HERE / "answers.txt")
        case []:
            pass
        case _:
            sys.exit(__doc__)
    m203.HERE = HERE  # type: ignore[misc]
    broken: list[str] = []
    for name in RUNS:
        rows = read(name)
        for what in dict.fromkeys(w for _, w in rows):
            now, again, older = (ratio(rows, what, w) for w in ("now", "before, again", "older"))
            n = sum(w == what for _, w in rows)
            print(f"\n## {name}, {what}: {n} requests. To before: now {now:.3f}, again {again:.3f}, older {older:.3f}\n")
            if n < 20:
                m203.table({k: r for k, r in rows.items() if k[1] == what}, what, ("before", "before, again", "now", "older"))
            if now > (0.90 if what == "first line wrong" else 1.05):
                broken.append(f"2 or 3: {name}, {what}: {now:.3f}")
        for (request, what), r in rows.items():
            gap = {w: (m203.median(r["now"]) - m203.median(r[w])) / 1000 for w in ("before", "older")}
            pairs = [a - b for a, b in zip(r["now"], r["before"], strict=True)]
            if gap["before"] > 100:
                broken.append(f"4: {request}, {what}: {gap['before']:+.0f} ms, slower in {sum(p > 0 for p in pairs)} of {len(pairs)} rounds")
            if what == "first line wrong" and gap["older"] > 100:
                broken.append(f"2: {request}, {what}: {gap['older']:+.0f} ms to older")
        print("The command before, a second time, over 100 ms slower than the first time:\n")
        m203.slower({k: {w: r[w] for w in ("before", "before, again")} for k, r in rows.items()}, "before")
    print("\n## Large requests\n\n(now is the command before, and mixed the public command)")
    m203.large("limits", ("now", "mixed", "before"))
    print("\n## Conditions that are broken\n")
    print("\n".join("- " + b for b in broken) or "none")


if __name__ == "__main__":
    main()
