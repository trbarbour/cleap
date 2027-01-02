#!/usr/bin/env python3
"""Step M227A: replies of `#logic_neg_show (explaining)`, compared with step M227's records.

    python3 scripts/m227a/check.py DIR    # asks the command, four processes at once, and prints the counts

It asks step M227's 6,279 requests, with the word and without. With the word the reply has to be the one without it, and then the recorded explanation, letter by letter. The records were judged without Lean.
First `lake build Drawn Drawn227` in `scripts/m227`, and here the clients that `scripts/m227/Pairs.lean` imports, `Cleap.Bridge.M180Client`, `Cleap.Bridge.M191Client`, `Cleap.Bridge.M201Client` and `Cleap.Bridge.NegFind`.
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


M227 = load("m227", "run")
M184A = load("m201a", "check").M184A
M184A.HEAD = "import Cleap.Bridge.M214Client\nimport Cleap.Bridge.M218Client\nimport Cleap.Bridge.M227Client\nimport Drawn\nimport Drawn227\n" + M184A.HEAD


def group(r: dict[str, Any]) -> str:
    was, now = M227.explained(r["before"]), M227.explained(r["said"])
    return "explained before" if was else "explained since this step" if now else "a reason, or no evidence"


def main(args: list[str]) -> None:
    if len(args) != 1:
        sys.exit(__doc__)
    out = Path(args[0]).resolve()
    out.mkdir(parents=True, exist_ok=True)
    asked = [a for _, a in M227.asks()]
    rows = M227.rows_of(SCRIPTS / "m227/runs.jsonl")
    assert [r["key"] for r in rows] == [a.key for a in asked]
    # `Drawn` and `Drawn227` are modules of step M227's own package.
    said = M184A.everywhere(SCRIPTS / "m227", out, [a.lean() for a in asked], ("", "(explaining) "))
    # Lean ends each message with a line end.
    wrong = [f"{r['key']}:\n{more}" for r, (plain, more) in zip(rows, said, strict=True) if more != f"{plain.rstrip(chr(10))}\n{r['said']}\n"]
    for name, n in sorted(Counter(map(group, rows)).items()):
        print(f"{name}: {n}")
    print(f"requests: {len(asked)}, not as recorded: {len(wrong)}" + "".join(f"\n  {x}" for x in wrong[:10]))
    if wrong:
        sys.exit(1)


if __name__ == "__main__":
    main(sys.argv[1:])
