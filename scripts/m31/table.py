#!/usr/bin/env python3
"""Step M31: the table of `Cleap/Bridge/M31Table.lean`, one line of evidence for each of the 562 requests of set E.

    table.py             prints the list of requests and the parts of the table
    table.py --check     compares them with the file
    table.py --write     puts them into the file

The requests are those of step M17's `outcomes.tsv`, in its order. The evidence is that of the steps M17 and M23 to M27, read or worked out again by the
functions of `scripts/m26/join.py`. Where there are several kinds, the first of these is taken: a sum (step M17's, or else M24's, or else M27's), step
M23's derivation, step M25's box, step M26's derivation. A box beside a sum is kept as further evidence. Nothing here is trusted: Lean's kernel checks
each line on the system that it draws itself."""
import re
import sys
import textwrap
from collections import Counter
from pathlib import Path

SCRIPTS = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(SCRIPTS / "m26"))

import boxes  # noqa: E402
import join  # noqa: E402
from check import systems  # noqa: E402
from manifest import frozen, index, numbers, requested  # noqa: E402

TABLE = SCRIPTS.parent / "Cleap/Bridge/M31Table.lean"
PART = 71
WORK = 100


def evidence() -> list[tuple[int, list[tuple[str, str]]]]:
    """For each request its place, and its evidence as pairs of a source and Lean's text, the witness first."""
    drawn, entries = systems(), frozen()
    assert [e.system for e in entries] == list(requested()), "the order of the requests isn't that of step M17"
    requests = {e.system: drawn[index(e)] for e in entries}
    m17 = {name: numbers(text) for name, text in join.exclusions(SCRIPTS / "m17/outcomes.tsv", "no result").items()}
    m24 = join.early_sums(SCRIPTS / "m24", requests)
    m27 = join.combined_sums(SCRIPTS / "m27", requests, m24)
    m23, m25 = join.exclusions(SCRIPTS / "m23/derivations.tsv", None), boxes.frozen_boxes()
    out = []
    for e in entries:
        name, found = e.system, []
        if e.numbers is not None:
            found.append(("M26 point", f".point {e.numbers}"))
        for step, sums in (("M17", m17), ("M24", m24), ("M27", m27)):
            if name in sums and not found:
                found.append((f"{step} sum", f".sum {sums[name]}"))
        if name in m23 and not found:
            found.append(("M23 derivation", f".rounding {boxes.lean(m23[name])}"))
        box = m25.get(name)
        if isinstance(box, boxes.Box):
            found.append(("M25 box", f".box {box.multipliers} {WORK}"))
        elif box is not None:
            found.append(("M26 derivation", f".rounding {boxes.lean(box.derivation)}"))
        assert found, f"{name} has no evidence"
        out.append((index(e), found))
    return out


def filled(text: str) -> str:
    return textwrap.fill(text, 136, initial_indent="  ", subsequent_indent="    ", break_on_hyphens=False)


def blocks() -> dict[str, str]:
    """The definitions that belong into the file, by their names."""
    lines = evidence()
    out = {"places": "def places : List Nat := [\n" + textwrap.fill(", ".join(str(i) for i, _ in lines), 136, initial_indent="  ",
                                                                   subsequent_indent="  ") + "]\n"}
    for k in range(0, len(lines), PART):
        entries = [filled(f"line {i} ({found[0][1]})" + (f" [{', '.join(x for _, x in found[1:])}]" if found[1:] else "")) for i, found in lines[k:k + PART]]
        name = f"part{k // PART + 1}"
        out[name] = f"def {name} : List Entry := [\n" + ",\n".join(entries) + "]\n"
    return out


def main() -> None:
    made = blocks()
    print(dict(Counter(" and ".join(source for source, _ in found) for _, found in evidence())), file=sys.stderr)
    if "--write" in sys.argv:
        text = TABLE.read_text()
        for name, block in made.items():
            text, n = re.subn(rf"^def {name} : .*?\]\n(?=\n)", lambda _: block, text, flags=re.S | re.M)
            assert n == 1, name
        TABLE.write_text(text)
    elif "--check" in sys.argv:
        text = TABLE.read_text()
        assert all(block in text for block in made.values()), "the table of M31Table.lean is another one"
        print("the table of M31Table.lean is made from the evidence of the steps M17 and M23 to M27")
    else:
        print("\n".join(made.values()), end="")


if __name__ == "__main__":
    main()
