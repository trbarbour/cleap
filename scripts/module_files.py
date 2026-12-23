#!/usr/bin/env python3
"""Step I15.3 (doc/TASK-I15.md N5, N7): the tree's files with a `module` header, and what is asked of them.

* **No hidden body is given away** (N7). A proof that uses `simp [f]` or `rw [f]` makes Lean write the equation lemma
  of `f`, which states its body, to the module's public file, and an edit of the body then rebuilds every client
  (doc/reports/REPORT-I15.md section 2). Read from the compiled file by `scripts/public-file.lean --leaks`.
* **A reader of bodies asks whether they are there** (N5). Inside a module a hidden body looks like an axiom. A legacy
  file is given every body, and no module can import a legacy file, so only a reader that is a module itself is
  concerned: it must import `Cleap.Meta.Body` (`bodyOf`, `requireBodies`).
* **`import all` has a reason** (N7): a comment on its line, or on the line before.

Usage: scripts/module_files.py [TREE]    needs the compiled files of the tree (`lake build`)
Exit: 0 all hold; 1 a finding; 2 a file can't be read
"""
import re
import subprocess
import sys
from pathlib import Path
from typing import Final

import lean_header

ROOT: Final = Path(__file__).resolve().parent.parent
EXCLUDED: Final = (".lake", ".git", "scripts")    # as in `lake exe inventory`
BODY_READER: Final = re.compile(r"\.value[?!]|\baxiomInfo\b|\bgetUsedConstants|\bcollectAxioms\b|\bdefnInfo\b")
IMPORT_ALL: Final = re.compile(r"^(?:public\s+)?(?:meta\s+)?import\s+all\s+\S+[ ]*(.*)$")


def module_files(tree: Path) -> dict[str, tuple[Path, str, lean_header.Header]]:
    """The files with a `module` header: by module name, the path, the text and the header."""
    out: dict[str, tuple[Path, str, lean_header.Header]] = {}
    for p in sorted(tree.rglob("*.lean")):
        rel = p.relative_to(tree)
        if any(part in EXCLUDED for part in rel.parts):
            continue
        text = p.read_text(encoding="utf-8")
        try:
            header = lean_header.parse(text)
        except lean_header.HeaderError as e:
            raise ValueError(f"{rel}: {e}") from e
        if header.is_module:
            out[".".join(rel.with_suffix("").parts)] = (p, text, header)
    return out


def text_findings(name: str, text: str, header: lean_header.Header) -> list[str]:
    out: list[str] = []
    if name != "Cleap.Meta.Body" and BODY_READER.search(text) and "Cleap.Meta.Body" not in header.modules():
        out.append(f"{name}: reads bodies inside a module without `Cleap.Meta.Body` (N5)")
    lines = text.split("\n")
    for i, line in enumerate(lines):
        m = IMPORT_ALL.match(line)
        if m and not m.group(1).startswith("--") and not (i > 0 and lines[i - 1].startswith("--")):
            out.append(f"{name}: line {i + 1}: `import all` without a comment that says why (N7)")
    return out


def main() -> int:
    tree = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else ROOT
    try:
        files = module_files(tree)
    except ValueError as e:
        print(f"module_files: {e}", file=sys.stderr)
        return 2
    findings = [f for name, (_, text, header) in files.items() for f in text_findings(name, text, header)]
    if files:
        oleans = [tree / ".lake/build/lib/lean" / Path(*name.split(".")).with_suffix(".olean") for name in files]
        missing = [str(o) for o in oleans if not o.exists()]
        if missing:
            print(f"module_files: not compiled: {', '.join(missing)}", file=sys.stderr)
            return 2
        r = subprocess.run(["lean", "--run", str(ROOT / "scripts/public-file.lean"), "--leaks", *map(str, oleans)],
                           text=True, capture_output=True)
        if r.returncode not in (0, 1) or r.stderr or (r.returncode == 1) != bool(r.stdout):
            print(f"module_files: public-file.lean: {r.stdout}{r.stderr}", file=sys.stderr)
            return 2
        findings += [f"the public file states a hidden body (N7): {line}" for line in r.stdout.splitlines()]
    for f in findings:
        print(f"module_files: {f}", file=sys.stderr)
    if not findings:
        print(f"module_files: {len(files)} files with a `module` header; no hidden body is given away")
    return 1 if findings else 0


if __name__ == "__main__":
    sys.exit(main())
