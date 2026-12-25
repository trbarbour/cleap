#!/usr/bin/env python3
"""Step M26: the table of `Cleap/Bridge/M26Tests.lean`, every point of `answers.tsv` with its system.

    cases.py           prints the table
    cases.py --check   compares it with the file"""
import sys
import textwrap

from check import systems
from manifest import HERE, frozen, index


def table() -> str:
    drawn, out = systems(), []
    for e in frozen():
        if e.numbers is not None:
            n, guards = drawn[index(e)]
            out.append(textwrap.fill(f"⟨{index(e)}, {n}, {guards}, {e.numbers}, {e.output}, {e.side}, {e.work}⟩", 136, initial_indent="  ",
                                     subsequent_indent="    ", break_on_hyphens=False))
    return "def points : List Point := [\n" + ",\n".join(out) + "]\n"


def main() -> None:
    if "--check" in sys.argv:
        assert table() in (HERE / "../../Cleap/Bridge/M26Tests.lean").read_text(), "the table of M26Tests.lean isn't that of answers.tsv"
        print("the table of M26Tests.lean is that of answers.tsv")
    else:
        print(table(), end="")


if __name__ == "__main__":
    main()
