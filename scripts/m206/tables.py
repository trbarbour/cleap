#!/usr/bin/env python3
"""Step M206: the tables of the report.

    tables.py --pack DIR DIR2     packs run.sh's records of the first run and of the one with `mixed` into the files beside this program, and prints the tables
    tables.py                     prints the tables from those

The files are as step M203's summary.py describes them. `now` is the public command of that time (`#m203_one`), `again` the same a second time, `lazy` is `#m206_lazy`, `mixed` was `#m206_mixed` and is the public command since step M206A, and `before` the command until step M203A."""
import shutil
import sys
from pathlib import Path
from typing import Final

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "m203"))
import summary as m203  # noqa: E402

HERE: Final = Path(__file__).resolve().parent
RUNS: Final = ("whole-long", "whole-new", "whole-dense", "whole-short", "wrong-long", "wrong-new", "parts-long", "parts-new", "depth-long", "depth-new")
LOST: Final = ("exams-10", "exams-9", "exams-7", "bakery-100", "exams-8", "bakery-110", "bakery-82")
"""The requests that step M203A made over 100 ms slower where the first line is wrong."""


def pack(prefix: str, out: Path) -> None:
    for name in RUNS:
        (HERE / f"{prefix}{name}.tsv").write_text(m203.packed((out / f"{name}.txt").read_text(encoding="utf-8").splitlines()), encoding="utf-8")
    shutil.copyfile(out / "limits-large.txt", HERE / f"{prefix}limits.tsv")


def over(rows: m203.Values, base: str, ways: tuple[str, ...]) -> None:
    """The medians of these ways that are over 100 ms slower than `base`."""
    print(f"Medians over 100 ms slower than {base}:\n")
    m203.slower({k: {w: r[w] for w in (base, *ways)} for k, r in rows.items()}, base)
    print()


def tables(prefix: str, form: str, right: tuple[str, ...], checks: tuple[str, ...]) -> None:
    """One run. `form` is the new command, `right` the ways with right evidence, and `checks` those of the parts, the depths and the large requests."""
    print(f"\n# The run with {form}")
    for cohort in ("long", "new", "dense"):
        rows = m203.read(f"{prefix}whole-{cohort}")
        print(f"\n## {cohort}: right evidence, from syntax to message, medians in ms\n")
        m203.table(rows, "whole", right)
        over(rows, "now", ("again", form))
    short = m203.read(f"{prefix}whole-short")
    sums = {w: sum(m203.median(r[w]) for r in short.values()) / 1000 for w in right}
    print(f"\n## {len(short)} short requests, ms together\n\n" + ", ".join(f"{w} {x:,.0f} ({x / sums['now']:.3f})" for w, x in sums.items()))
    for way in ("again", form):
        gaps = sorted((m203.median(r[way]) - m203.median(r["now"])) / 1000 for r in short.values())
        print(f"- {way}: from {gaps[0]:+.1f} to {gaps[-1]:+.1f} ms at the median")
    for cohort in ("long", "new"):
        rows = m203.read(f"{prefix}wrong-{cohort}")
        for what in ("first", "middle", "last"):
            print(f"\n## {cohort}: {what} line wrong, ms\n")
            m203.table(rows, f"{what} line wrong", ("now", "again", form, "before"))
        over(rows, "now", ("again", form))
        first = {k: r for k, r in rows.items() if k[1] == "first line wrong"}
        over(first, "before", ("now", form))
        for (name, _), r in first.items():
            if name in LOST:
                now, new = ((m203.median(r[w]) - m203.median(r["before"])) / 1000 for w in ("now", form))
                print(f"- {name}, to before: now {now:+,.0f} ms, {form} {new:+,.0f}")
        print(f"\n## {cohort}: heartbeats of the check, thousands\n")
        m203.table(m203.read(f"{prefix}parts-{cohort}"), "check, heartbeats", checks)
        print(f"## {cohort}: least recursion depth\n")
        m203.table(m203.read(f"{prefix}depth-{cohort}"), "depth", checks, 1)
    m203.large(f"{prefix}limits", checks)


def main() -> None:
    match sys.argv[1:]:
        case ["--pack", first, second]:
            pack("", Path(first))
            pack("mixed-", Path(second))
        case []:
            pass
        case _:
            sys.exit(__doc__)
    m203.HERE = HERE  # type: ignore[misc]
    tables("", "lazy", ("now", "again", "lazy", "before"), ("now", "lazy", "before"))
    tables("mixed-", "mixed", ("now", "again", "mixed"), ("now", "mixed"))


if __name__ == "__main__":
    main()
