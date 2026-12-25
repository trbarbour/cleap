#!/usr/bin/env python3
"""Step CA14B: are faulty loops noticed? Each fault is put into a copy of CA14B, and the named module must then be refused
at the named definition. Nothing in the checkout changes. From the repository's root:

    nix-shell agda/toolchain.nix --run "python3 agda/ca14b/mutants.py"
"""
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

AGDA = Path(__file__).resolve().parent.parent
LOOP = "clients/CA14B/Loop.agda"
# The fault, the text in Loop.agda, what it becomes, and the module and definition that must fail.
FAULTS: list[tuple[str, str, str, str, str]] = [
    ("the last chunk is dropped", "last vs (completed s) p", "last [] (completed s) p", "Correct", "round-says"),
    ("a stop loses the chunk", "= last vs stopped p", "= last [] stopped p", "Correct", "round-follows"),
    ("a completed run is called stopped", "round vs s []      h       (p , _)      = last vs (completed s) p",
     "round vs s []      h       (p , stop)   = last vs stopped p\n  round vs s []      h       (p , more _) = last vs (completed s) p",
     "Correct", "round-says"),
    ("a cut is called exhausted", "last vs (completed s) p", "last vs (completed exhausted) p", "Correct", "round-says"),
    ("chunks are left in the state", "vs ,, loop (resume (suc q) (state [] s (i ∷ k)))", "vs ,, loop (resume (suc q) (state vs s (i ∷ k)))", "Loop", "round"),
    ("a quota of q is taken for q + 1", "vs ,, loop (resume (suc q) (state [] s (i ∷ k)))", "vs ,, loop (resume q (state [] s (i ∷ k)))", "Loop", "round"),
]


def definition(text: str, line: int) -> str:
    """The name at the head of the clause that contains this line."""
    lines = text.splitlines()[:line]
    return next(m[1] for row in reversed(lines) if (m := re.match(r" {0,4}([a-z][\w-]*) .*[:=]", row)))


def main() -> int:
    wrong = 0
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        for part in ("src", "clients"):
            shutil.copytree(AGDA / part, root / part)
        shutil.copy(next(AGDA.glob("*.agda-lib")), root)
        original = (root / LOOP).read_text()
        for fault, old, new, module, where in [("no fault", "", "", "Controls", "")] + FAULTS:
            if old and original.count(old) != 1:
                sys.exit(f"mutants.py: the text for '{fault}' isn't there exactly once")
            (root / LOOP).write_text(original.replace(old, new) if old else original)
            done = subprocess.run(["agda", f"clients/CA14B/{module}.agda"], cwd=root, capture_output=True, text=True)
            if old:
                found = re.search(rf"CA14B/{module}\.agda:(\d+)\.\S+ error: \[(\w+)\]", done.stdout)
                at = definition((root / f"clients/CA14B/{module}.agda").read_text(), int(found[1])) if found else None
                right = done.returncode != 0 and at == where
                print(f"{fault}: {f'{found[2]} in {module}.{at}' if found else 'no error in ' + module}{'' if right else '  NOT AS EXPECTED'}")
            else:
                right = done.returncode == 0
                print(f"{fault}: {'accepted' if right else done.stdout}")
            wrong += not right
    return 1 if wrong else 0


if __name__ == "__main__":
    sys.exit(main())
