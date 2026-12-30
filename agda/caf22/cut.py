#!/usr/bin/env python3
"""The proposal of step CAF22, for a private copy only: cut.py COPY moves seven slow closed proofs to modules that nobody imports.

COPY is a disposable checkout of the base. In each of seven directories the proof over all small cases leaves `Controls`, which up to 38
directories import, for a new module `All` beside it. No statement and no proof changes. What the proof is about stays public in `Controls`,
except in CA31D, whose helpers are private and move with it. The landed study isn't touched: its files belong to their steps.
"""
from __future__ import annotations

import sys
from pathlib import Path
from typing import Final

HEAD: Final = """{{-# OPTIONS --safe --cubical-compatible #-}}

-- Step {0}, the closed case that goes through all small inputs. Nobody imports this module, so
-- it is checked once.
module {0}.All where

open import Kics.Base
"""
SIZE: Final = "CA15C.Finite using (size)"
TOTAL: Final = "CA18H.Lists using (total)"
SMALL: Final = "CA28P.Controls using (small)"
CASES: Final = "all-small :"
# Directory, where the moved text begins, how its last line reads, what `All` imports
MOVES: Final = (
    ("CA24K", CASES, "all-small = refl , refl , refl , refl", (SIZE, "CA24K.Controls")),
    ("CA27F", CASES, "all-small = refl , refl , refl , refl , refl , refl", (SIZE, "CA27F.Union", "CA27F.Controls")),
    ("CA28P", CASES, "all-small = refl , refl", (SIZE, "CA28P.Three", "CA28P.Controls")),
    ("CA29D", CASES, "all-small = refl", ("CA29D.Controls",)),
    ("CA30E", "all-tested :", "all-tested = refl", ("CA30E.Controls",)),
    ("CA30R", CASES, "all-small = refl", (TOTAL, SMALL, "CA29D.Controls using (three)", "CA30R.Controls")),
    ("CA31D", "private\n  outside : Nat", "all-small = refl", ("Agda.Builtin.Nat using (_-_ ; _<_)", TOTAL, "CA27F.Union using (Block)", SMALL, "CA29D.Controls using (three ; by-table)",
                                                               "CA29D.Forest using (Family)", "CA30R.Ledger", "CA31D.Two")),
)
VARIABLES: Final = {"CA31D": "private variable\n  j n : Nat\n\n"}


def parted(text: str, begin: str, last: str) -> tuple[str, str]:
    """The module without the moved text, and that text."""
    at = text.index(begin)
    end = text.index(last + "\n", at) + len(last) + 1
    return text[:at] + text[end:].lstrip("\n"), text[at:end]


def main() -> int:
    clients = Path(sys.argv[1]) / "agda/clients"
    for step, begin, last, imports in MOVES:
        old, new = clients / step / "Controls.agda", clients / step / "All.agda"
        if new.exists():
            raise SystemExit(f"{new} exists")
        left, moved = parted(old.read_text(encoding="utf-8"), begin, last)
        old.write_text(left, encoding="utf-8")
        new.write_text(HEAD.format(step) + "".join(f"open import {i}\n" for i in imports) + "\n" + VARIABLES.get(step, "") + moved, encoding="utf-8")
    print(f"{len(MOVES)} proofs moved")
    return 0


if __name__ == "__main__":
    sys.exit(main())
