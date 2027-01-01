#!/usr/bin/env python3
"""Step M203A: the tables of the report.

    tables.py --pack DIR     packs run.sh's records in DIR into the files beside this program, and prints the tables
    tables.py                prints the tables from those

The files are as step M203's summary.py describes them. `today` there is the command before, `again` the same a second time, and `now` the public command."""
import shutil
import sys
from pathlib import Path
from typing import Final

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "m203"))
import summary as m203  # noqa: E402

HERE: Final = Path(__file__).resolve().parent
RUNS: Final = ("whole-long", "whole-new", "whole-dense", "parts-dense", "whole-short", "wrong-long", "wrong-new")


def pack(out: Path) -> None:
    for name in RUNS:
        (HERE / f"{name}.tsv").write_text(m203.packed((out / f"{name}.txt").read_text(encoding="utf-8").splitlines()), encoding="utf-8")
    shutil.copyfile(out / "limits-large.txt", HERE / "limits.tsv")
    shutil.copyfile(out / "answers.txt", HERE / "answers-recorded.txt")


def main() -> None:
    match sys.argv[1:]:
        case ["--pack", out]:
            pack(Path(out))
        case []:
            pass
        case _:
            sys.exit(__doc__)
    m203.HERE = HERE  # type: ignore[misc]
    ways, two = ("today", "again", "now"), ("today", "now")
    for cohort in ("long", "new", "dense"):
        whole = m203.read(f"whole-{cohort}")
        print(f"\n## {cohort}: from syntax to message, medians in ms\n")
        m203.table(whole, "whole", ways)
        print("Medians over 100 ms slower than before:\n")
        m203.slower(whole)
    parts = m203.read("parts-dense")
    print("\n## dense: heartbeats of the check, thousands\n")
    m203.table(parts, "check, heartbeats", two)
    more = [name for (name, what), r in parts.items() if what == "check, heartbeats" and r["now"][0] > r["today"][0]]
    print(f"More heartbeats than before: {', '.join(more) or 'none'}")
    m203.shorts(m203.read("whole-short"), ways)
    for cohort in ("long", "new"):
        wrong = m203.read(f"wrong-{cohort}")
        for what in ("line 0 wrong", "last line wrong"):
            print(f"\n## {cohort}: {what}, ms\n")
            m203.table(wrong, what, two)
        print("Medians over 100 ms slower than before:\n")
        m203.slower(wrong)
    m203.large("limits", two)
    print("\n## Where checks stop\n")
    print((HERE / "answers-recorded.txt").read_text(encoding="utf-8"))


if __name__ == "__main__":
    main()
