#!/usr/bin/env python3
"""Step M214A: replies of `#logic_neg_show (explaining)`, compared with step M214's records.

    python3 scripts/m214a/check.py DIR    # asks the command, four processes at once, and prints the counts

It asks step M214's 2,847 requests, with the word and without. With the word the reply has to be the one without it, and then the recorded explanation, letter by letter. The records were compared with looking for results without Lean.
First build the clients that `scripts/m214/One.lean` imports, `Cleap.Bridge.M180Client`, `Cleap.Bridge.M191Client`, `Cleap.Bridge.M201Client` and `Cleap.Bridge.NegFind`.
"""

from __future__ import annotations

import importlib.util
import json
import sys
from collections import Counter
from pathlib import Path
from typing import Any

SCRIPTS = Path(__file__).resolve().parent.parent


def load(step: str, file: str) -> Any:
    spec = importlib.util.spec_from_file_location(f"{step}_{file}", SCRIPTS / step / f"{file}.py")
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[f"{step}_{file}"] = module
    spec.loader.exec_module(module)
    return module


M214 = load("m214", "run")
M184A = load("m201a", "check").M184A
M184A.HEAD = "import Cleap.Bridge.M214Client\n" + M184A.HEAD


def group(r: dict[str, Any]) -> str:
    was, now = M214.explained(r["before"]), M214.explained(r["said"])
    return "explained before" if was else f"explained since this step ({'a sum' if r['form'] in M214.SUMS else 'a cycle'})" if now else "a reason, or no evidence"


def main(args: list[str]) -> None:
    if len(args) != 1:
        sys.exit(__doc__)
    out = Path(args[0]).resolve()
    out.mkdir(parents=True, exist_ok=True)
    asked = M214.asks()
    rows = [json.loads(x) for x in (SCRIPTS / "m214/runs.jsonl").read_text().splitlines()]
    assert [r["key"] for r in rows] == [a.key for a in asked]
    said = M184A.everywhere(M184A.ROOT, out, [a.lean() for a in asked], ("", "(explaining) "))
    # Lean ends each message with a line end.
    wrong = [f"{r['key']}:\n{more}" for r, (plain, more) in zip(rows, said, strict=True) if more != f"{plain.rstrip(chr(10))}\n{r['said']}\n"]
    for name, n in sorted(Counter(map(group, rows)).items()):
        print(f"{name}: {n}")
    print(f"requests: {len(asked)}, not as recorded: {len(wrong)}" + "".join(f"\n  {x}" for x in wrong[:10]))
    if wrong:
        sys.exit(1)


if __name__ == "__main__":
    main(sys.argv[1:])
