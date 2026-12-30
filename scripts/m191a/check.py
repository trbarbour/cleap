#!/usr/bin/env python3
"""Step M191A: replies of `#logic_neg_show (explaining)`, compared with the records of steps M184 and M191.

    python3 scripts/m191a/check.py DIR    # asks the command, four processes at once, and prints the counts

It asks step M184's 2,145 requests and step M191's 693 new ones, with the word and without. With the word the reply has to be the one without it, and then the recorded explanation. For evidence with a part for each alternative that is step M191's,
and else step M184's. Both were compared with trying every case without Lean. First build the clients that `scripts/m191/Ways.lean` imports, and `Cleap.Bridge.NegFind`.
"""

from __future__ import annotations

import importlib.util
import json
import sys
from collections import Counter
from pathlib import Path
from typing import Any, NamedTuple

SCRIPTS = Path(__file__).resolve().parent.parent
NO_EVIDENCE = "how much is excluded isn't said: the table has no evidence at this request"
ABSENCE = "how much is excluded isn't said (absence): the evidence is an absence rule, which has no guards to add up"
CHOICE = "how much is excluded isn't said (alternatives): "


def load(step: str, file: str) -> Any:
    spec = importlib.util.spec_from_file_location(f"{step}_{file}", SCRIPTS / step / f"{file}.py")
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[f"{step}_{file}"] = module
    spec.loader.exec_module(module)
    return module


M184A = load("m184a", "check")
M191 = load("m191", "run")
M184A.HEAD = "import Cleap.Bridge.M180Client\nimport Cleap.Bridge.M191Client\n" + M184A.HEAD


class Case(NamedTuple):
    key: str
    lean: str
    said: str
    group: str


def group(said: str, choice: bool) -> str:
    return ("a choice, " if choice else "no choice, ") + ("explained" if said.startswith("how much is excluded: ") else "a reason")


def record(step: str) -> list[dict[str, Any]]:
    return [json.loads(x) for x in (SCRIPTS / step / "runs.jsonl").read_text().splitlines()]


def cases() -> list[Case]:
    out: list[Case] = []
    choices = 0
    for a, r in zip(M184A.M177.asks(), record("m184"), strict=True):
        assert a.key == r["key"]
        if r["said"].startswith(CHOICE):
            choices += 1
        else:
            out.append(Case(a.key, a.lean(), r["said"], group(r["said"], False)))
    for i, (a, r) in enumerate(zip(M191.asks(), record("m191"), strict=True)):
        assert a.key == r["key"] and (i >= choices or r["kinds"])
        # Step M191's own command said something else where there is no evidence for alternatives.
        many = bool(r["kinds"]) and not r["kinds"][0].startswith("whole ")
        assert many or r["kinds"] in ([], ["whole absence"]), a.key
        said = r["said"] if many else ABSENCE if r["kinds"] else NO_EVIDENCE
        out.append(Case(a.key, a.lean(), said, group(said, many)))
    return out


def main(args: list[str]) -> None:
    if len(args) != 1:
        sys.exit(__doc__)
    out = Path(args[0]).resolve()
    out.mkdir(parents=True, exist_ok=True)
    asked = cases()
    said = M184A.everywhere(M184A.ROOT, out, [c.lean for c in asked], ("", "(explaining) "))
    # Lean ends each message with a line end.
    wrong = [f"{c.key}:\n{more}" for c, (plain, more) in zip(asked, said, strict=True) if more != f"{plain.rstrip(chr(10))}\n{c.said}\n"]
    for name, n in sorted(Counter(c.group for c in asked).items()):
        print(f"{name}: {n}")
    print(f"requests: {len(asked)}, not as recorded: {len(wrong)}" + "".join(f"\n  {x}" for x in wrong[:10]))
    if wrong:
        sys.exit(1)


if __name__ == "__main__":
    main(sys.argv[1:])
