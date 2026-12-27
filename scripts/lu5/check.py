#!/usr/bin/env python3
"""Step LU5: what the linter does to the definitions of Cleap/Tests/LU5Tests.lean, and how often the rule speaks in the repository.

    python3 scripts/lu5/check.py same     # with and without the linter: the same constants, term for term; its warnings are where the tests pin them
    python3 scripts/lu5/check.py count    # every `@[logic]` definition in the checked-in Lean files

First `lake build` here and `lake build Cleap Cleap.Tests.LU5Tests` at the root.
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
    r = subprocess.run(["lake", "env", "lean", *args], cwd=HERE, capture_output=True, text=True, check=False)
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
    body = re.sub(r'^(?:/-- [^\n]*-/\n)?elab "(?:marked|guards_of) .*?\n\n', "", body, flags=re.M | re.S)
    return re.sub(r"^(?:marked|guards_of) ", "", body, flags=re.M), pinned


def same() -> None:
    body, pinned = cases()
    head = "import Cleap.Bridge.AddRefRec\nimport Cleap.Bridge.GraphGenPair\nimport Cleap.Bridge.LU5Scope\n{}open Lean Elab Command\nopen Cleap.Std (N)\n"
    seen: list[tuple[list[str], int]] = []
    for extra in ("", "import Warn\n", "import Warn\nset_option linter.lu5.choiceScope false\n"):
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "Cases.lean"
            path.write_text(head.format(extra) + body + DUMP)
            out = lean("-Dbackward.match.sparseCases=false", str(path))
        seen.append(([x for x in out.splitlines() if x.startswith("CONST ")], out.count("only for the alternative on the left")))
    (plain, none), (linted, said), (off, silent) = seen
    print(f"{len(plain)} constants; the same with the linter: {plain == linted}, and with it switched off: {plain == off}")
    print(f"warnings: {none} without it, {said} with it, {silent} switched off")
    # Two definitions with a place are there for their graphs alone.
    print(f"places in the tests: {pinned}, and one each in `shared` and `notShared`")
    if not (plain and plain == linted == off and (none, said, silent) == (0, pinned + 2, 0)):
        sys.exit("NOT as expected")


def count() -> None:
    files = subprocess.run(["git", "grep", "-lE", r"@\[logic(\]|,)", "--", "*.lean"], cwd=ROOT, capture_output=True, text=True, check=True).stdout.split()
    rows = [json.loads(x) for x in lean("--run", "Count.lean", *(str(ROOT / f) for f in files if f != str(TESTS.relative_to(ROOT)))).splitlines()]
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
