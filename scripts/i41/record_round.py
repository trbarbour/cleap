#!/usr/bin/env python3
"""Step I41: scripts/i35/take_round.py for a round in which batches landed: a batch gives its members, not itself. Reads only (GET).

    scripts/i41/record_round.py 4f38ff73..c353322b | gzip -9n > scripts/i41/round-3.20.json.gz
"""
from __future__ import annotations

import importlib.util
import json
import re
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Final

sys.dont_write_bytecode = True
SCRIPTS: Final = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(SCRIPTS / "i35"), str(SCRIPTS)]
import integrate       # noqa: E402
import main_checks     # noqa: E402

spec = importlib.util.spec_from_file_location("i35_take_round", SCRIPTS / "i35" / "take_round.py")
assert spec is not None and spec.loader is not None
earlier = importlib.util.module_from_spec(spec)
spec.loader.exec_module(earlier)


def expanded(trailer: str, subject: str) -> list[int]:
    if trailer != "[]":
        return [int(m) for m in re.findall(r"(\d+)@[0-9a-f]{40}", trailer)]
    m = earlier.NUMBER.search(subject)
    assert m is not None, f"a commit on main that names no pull request: {subject}"
    return [int(m.group(1) or m.group(2))]


def main() -> int:
    if len(sys.argv) != 2:
        print(__doc__, file=sys.stderr)
        return 2
    log = integrate.git("log", "--first-parent", "--reverse", f"--format=[%(trailers:key={main_checks.TRAILER},valueonly,separator=%x20)]%x09%s", sys.argv[1])
    prs = [n for line in log.split("\n") for n in expanded(*line.split("\t"))]
    assert len(prs) == len(set(prs))
    with ThreadPoolExecutor(6) as pool:
        json.dump({"repo": earlier.REPO, "span": sys.argv[1], "landings": list(pool.map(earlier.landing, prs))}, sys.stdout, indent=1)
    print()
    return 0


if __name__ == "__main__":
    sys.exit(main())
