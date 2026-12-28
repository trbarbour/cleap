#!/usr/bin/env python3
"""Step LU5: what the warning does to the definitions of Cleap/Tests/LU5Tests.lean, and how often the rule speaks in the repository.

    python3 scripts/lu5/check.py same     # with the warning and with it switched off: the same constants, term for term; as many warnings as the tests have places
    python3 scripts/lu5/check.py count    # every `@[logic]` definition in the checked-in Lean files

First `lake build Cleap Cleap.Bridge.AddRefRec Cleap.Bridge.GraphGenPair` at the root.
"""

from __future__ import annotations

import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
TESTS = ROOT / "Cleap" / "Tests" / "LU5Tests.lean"
DUMP = """
run_elab do
  let env ← Lean.getEnv
  let all := env.constants.map₂.toList.toArray.qsort (·.1.toString < ·.1.toString)
  for (n, c) in all do IO.println s!"CONST {n} {c.type.hash} {(c.value? (allowOpaque := true)).map (·.hash)}"
"""


def lean(*args: str) -> str:
    r = subprocess.run(["lake", "env", "lean", *args], cwd=ROOT, capture_output=True, text=True, check=False)
    if r.returncode:
        sys.exit("\n".join(x for x in (r.stdout + r.stderr).splitlines() if "error" in x) or r.stderr[-3000:])
    return r.stdout


def cases() -> tuple[str, int]:
    """The tests' definitions as a user would write them, and the number of places that the tests pin."""
    text = TESTS.read_text()
    pinned = len(re.findall(r"^@ \+", text, re.M))
    body = text[text.index("namespace Cleap.Tests.LU5Tests"):]
    body = re.sub(r"/--\n.*?-/\n(?=#guard_msgs)", "", body, flags=re.S)
    body = re.sub(r"^#guard_msgs.* in\n|^#(?:check|print).*\n", "", body, flags=re.M)
    body = re.sub(r"^set_option linter[^\n]*\n", "", body, flags=re.M)
    body = re.sub(r'^/-- [^\n]*-/\nelab "guards_of .*?\n\n', "", body, flags=re.M | re.S)
    return body.replace("guards_of ", ""), pinned


def same() -> None:
    body, pinned = cases()
    head = "import Cleap.Bridge.AddRefRec\nimport Cleap.Bridge.GraphGenPair\n{}open Lean Elab Command\nopen Cleap.Std (N)\n"
    seen: list[tuple[list[str], int]] = []
    # Both sides set the option: any `set_option`, also an unrelated one, moves the number in the name of one `_simp_` lemma of the `mutual` block.
    for extra in ("set_option linter.cleap.choiceScope true\n", "set_option linter.cleap.choiceScope false\n"):
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "Cases.lean"
            path.write_text(head.format(extra) + body + DUMP)
            out = lean("-Dbackward.match.sparseCases=false", str(path))
        seen.append(([x for x in out.splitlines() if x.startswith("CONST ")], out.count("only for the alternative on the left")))
    (on, said), (off, silent) = seen
    print(f"{len(on)} constants; the same with the warning and with it switched off: {on == off}")
    # Four definitions have a place that the tests don't pin: two are there for their graphs, two for the switch.
    print(f"warnings: {said}, for {pinned} places in the tests and 4 more in definitions where it is switched off there; {silent} switched off")
    if not (on and on == off and (said, silent) == (pinned + 4, 0)):
        sys.exit("NOT as expected")


def count() -> None:
    files = subprocess.run(["git", "grep", "-lE", r"@\[logic(\]|,)", "--", "*.lean"], cwd=ROOT, capture_output=True, text=True, check=True).stdout.split()
    rows = [json.loads(x) for x in lean("--run", str(HERE / "Count.lean"), *(str(ROOT / f) for f in files if f != str(TESTS.relative_to(ROOT)))).splitlines()]
    bad = [r for r in rows if "error" in r]
    found = [r for r in rows if r.get("found")]
    print(f"{len(rows)} definitions, {len(bad)} don't parse, {sum(r.get('choices', 0) > 0 for r in rows)} have a choice, {len(found)} are reported:")
    for r in found:
        print(f"  {Path(r['file']).relative_to(ROOT)}:{r['found'][0]['line']}  {r['text']}")


if __name__ == "__main__":
    match sys.argv[1:]:
        case ["same"]:
            same()
        case ["count"]:
            count()
        case _:
            sys.exit(__doc__)
