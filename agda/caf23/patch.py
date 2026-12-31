#!/usr/bin/env python3
"""The whole patch that CAF22's proposal needs, for a private copy only: patch.py COPY [STEP...] (step CAF23).

COPY is a disposable checkout. For each STEP (without one: all seven of `caf22/cut.py`) the closed proof over all small cases leaves
`clients/STEP/Controls.agda` for `clients/STEP/All.agda`, as cut.py does it. This also adds what the audit asks for: a `core-root` line in the
step's inventory, a line in its `roots.txt`, and a sentence in its trace. Every place must be there exactly once, or nothing is written.
"""
from __future__ import annotations

import sys
from collections.abc import Mapping, Sequence
from pathlib import Path
from typing import Final

HERE: Final = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "caf22"))
import cut  # noqa: E402

STEPS: Final = tuple(step for step, *_ in cut.MOVES)
LARGEST: Final = ("CA30R", "CA31D")


def before(text: str, line: str, new: str, where: Path) -> str:
    """`new` in front of the only such line, which keeps both lists in order."""
    lines = text.splitlines()
    if lines.count(line) != 1:
        raise SystemExit(f"{where}: not once: {line}")
    lines.insert(lines.index(line), new)
    return "\n".join(lines) + "\n"


def changes(repo: Path, step: str) -> dict[Path, str]:
    """The new text of each file that the move of one proof touches, two of them the steps' modules."""
    _, begin, last, imports = next(m for m in cut.MOVES if m[0] == step)
    clients, proof = repo / "agda/clients" / step, begin.split(" :")[0] if " :" in begin and not begin.startswith("private") else "all-small"
    controls, whole = clients / "Controls.agda", clients / "All.agda"
    if whole.exists():
        raise SystemExit(f"{whole} exists")
    left, moved = cut.parted(controls.read_text(encoding="utf-8"), begin, last)
    inventory, roots, trace = repo / f"agda/caf3/inventory/{step}.tsv", repo / f"agda/{step.lower()}/roots.txt", repo / f"doc/trace/{step}.md"
    kind = "core-root\tclients/{}/{}.agda\t--safe --cubical-compatible"
    return {
        controls: left,
        whole: cut.HEAD.format(step) + "".join(f"open import {i}\n" for i in imports) + "\n" + cut.VARIABLES.get(step, "") + moved,
        inventory: before(inventory.read_text(encoding="utf-8"), kind.format(step, "Controls"), kind.format(step, "All"), inventory),
        roots: before(roots.read_text(encoding="utf-8"), f"clients/{step}/Controls.agda", f"clients/{step}/All.agda", roots),
        trace: trace.read_text(encoding="utf-8").rstrip("\n") + f"\n\nThe closed case `{proof}`, over all small inputs, is in `clients/{step}/All.agda` (verified core), which no other module imports. "
               "The statement and the proof are those that `Controls` had (CAF23).\n",
    }


def apply(repo: Path, steps: Sequence[str]) -> Mapping[Path, str]:
    if unknown := set(steps) - set(STEPS):
        raise SystemExit(f"no such proof: {sorted(unknown)}")
    new = {p: t for s in steps for p, t in changes(repo, s).items()}
    for p, t in new.items():
        p.write_text(t, encoding="utf-8")
    return new


def main() -> int:
    new = apply(Path(sys.argv[1]), sys.argv[2:] or STEPS)
    print(f"{len(new)} files written")
    return 0


if __name__ == "__main__":
    sys.exit(main())
