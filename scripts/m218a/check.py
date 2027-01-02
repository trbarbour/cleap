#!/usr/bin/env python3
"""Step M218A: replies of `#logic_neg_show (explaining)`, compared with step M218's records.

    python3 scripts/m218a/check.py DIR    # asks the command, four processes at once, and prints the counts

It asks step M218's 4,299 requests, with the word and without. With the word the reply has to be the one without it, and then the recorded explanation, letter by letter. The records were judged without Lean.
First `lake build Drawn` in `scripts/m218`, and here the clients that `scripts/m218/Joint.lean` imports, `Cleap.Bridge.M180Client`, `Cleap.Bridge.M191Client`, `Cleap.Bridge.M201Client` and `Cleap.Bridge.NegFind`.
"""

from __future__ import annotations

import importlib.util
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


M218 = load("m218", "run")
M184A = load("m201a", "check").M184A
M184A.HEAD = "import Cleap.Bridge.M214Client\nimport Cleap.Bridge.M218Client\nimport Drawn\n" + M184A.HEAD


def group(r: dict[str, Any]) -> str:
    was, now = M218.explained(r["before"]), M218.explained(r["said"])
    return "explained before" if was else "explained since this step" if now else "a reason, or no evidence"


def main(args: list[str]) -> None:
    if len(args) != 1:
        sys.exit(__doc__)
    out = Path(args[0]).resolve()
    out.mkdir(parents=True, exist_ok=True)
    asked = [a for _, a in M218.asks()]
    rows = M218.rows_of(SCRIPTS / "m218/runs.jsonl")
    assert [r["key"] for r in rows] == [a.key for a in asked]
    # `Drawn` is a module of step M218's own package.
    said = M184A.everywhere(SCRIPTS / "m218", out, [a.lean() for a in asked], ("", "(explaining) "))
    # Lean ends each message with a line end.
    wrong = [f"{r['key']}:\n{more}" for r, (plain, more) in zip(rows, said, strict=True) if more != f"{plain.rstrip(chr(10))}\n{r['said']}\n"]
    for name, n in sorted(Counter(map(group, rows)).items()):
        print(f"{name}: {n}")
    print(f"requests: {len(asked)}, not as recorded: {len(wrong)}" + "".join(f"\n  {x}" for x in wrong[:10]))
    if wrong:
        sys.exit(1)


if __name__ == "__main__":
    main(sys.argv[1:])
