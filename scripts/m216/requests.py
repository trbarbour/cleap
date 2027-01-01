#!/usr/bin/env python3
"""Step M216: dense requests where one of density and length changes, as lines for Parts.lean: requests.py OUT"""
import random
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "m159"))
import made  # noqa: E402

if __name__ == "__main__":
    rng = random.Random("m216")
    sizes = [(5, 60), (25, 60), (50, 60), (100, 60), (25, 30), (25, 120)]
    Path(sys.argv[1]).write_text("".join(made.request(f"dense-{share}-{lines}", made.dense(rng, 80, share, lines)) + "\n" for share, lines in sizes), encoding="utf-8")
