#!/usr/bin/env python3
"""Step CA33A: is CA31A's copy still the problem of the guide's section 6? Run by hand (doc/reports/REPORT-CA33A.md).

    nix-shell agda/toolchain.nix --run 'python3 agda/ca33a/section6.py'

It takes the file `Stock.agda` that a reader is told to write out of doc/GETTING-STARTED-AGDA.md, puts it beside the landed clients in a
scratch copy, and lets Agda compare it with CA31A.Stock by `refl`: the declarations, their source terms, their programs and `ask`. Then it
changes the connector in the scratch copy, and the same comparison has to fail.
"""
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Final

AGDA: Final = Path(__file__).resolve().parents[1]
GUIDE: Final = AGDA.parent / "doc" / "GETTING-STARTED-AGDA.md"
BLOCK: Final = re.compile(r"^cat > clients/Stock\.agda <<'AGDA'\n(.*?)^AGDA$", re.M | re.S)
CONNECTOR: Final = ("((y + (y + y)) + y)", "((y + (y + y)) + (y + y))")
LINES: Final = [f"{name} : Guide.{part} ≡ Copy.{part}\n{name} = refl" for name, part in (
    ("a", "fit"), ("b", "joined"), ("c", "fitᴱ"), ("d", "joinedᴱ"), ("e", "fitᴸ"), ("f", "joinedᴸ"), ("g", "ask"))]
COMPARISON: Final = """{-# OPTIONS --safe --cubical-compatible #-}
module Compared where
open import Kics.Base
import Stock as Guide
import CA31A.Stock as Copy
""" + "\n".join(LINES) + "\n"


def accepted(root: Path, stock: str) -> tuple[bool, str]:
    (root / "clients" / "Stock.agda").write_text(stock)
    (root / "clients" / "Compared.agda").write_text(COMPARISON)
    done = subprocess.run(["agda", "Compared.agda"], cwd=root / "clients", capture_output=True, text=True)
    return done.returncode == 0, done.stdout


def main() -> None:
    blocks = BLOCK.findall(GUIDE.read_text())
    if len(blocks) != 1 or blocks[0].count(CONNECTOR[0]) != 1:
        sys.exit("ca33a: the guide doesn't have one Stock.agda with the known connector")
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        for part in ("src", "clients"):
            shutil.copytree(AGDA / part, root / part, ignore=shutil.ignore_patterns("_build"))
        same, said = accepted(root, blocks[0])
        if not same:
            sys.exit(f"ca33a: the guide and CA31A differ\n{said[-800:]}")
        print(f"equal by refl: {len(LINES)} definitions of the guide's section 6 and of CA31A.Stock")
        # The guide's own predictions would fail first, so only what comes before `ask` is kept, with `ask` itself.
        changed = blocks[0].replace(*CONNECTOR).split("\nplain :")[0] + "\n"
        same, said = accepted(root, changed)
        if same or "UnequalTerms" not in said:
            sys.exit(f"ca33a: a changed connector isn't noticed\n{said[-800:]}")
        print("a changed connector is noticed: UnequalTerms")


if __name__ == "__main__":
    main()
