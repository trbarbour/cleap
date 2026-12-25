#!/usr/bin/env python3
"""Step I32: which setting of `backward.match.sparseCases` each way to start Lean gives.

    scripts/i32/probe.py [--check]

Prints a table, tab separated: the way, its command, what sets the option, the value that Lean sees, and which of the
probe's matches Lean compiles to a sparse case split, with their axioms. `--check` compares it with `settings.tsv`.

Each way is tried with `probe.lean` in a copy of the project's own configuration (lakefile, toolchain, manifest) in a
temporary directory. The probe needs only Lean, so nothing of the library is built. About a minute.
"""

import argparse
import os
import re
import shutil
import subprocess
import sys
import tempfile
from dataclasses import dataclass
from pathlib import Path
from typing import Final

HERE: Final = Path(__file__).resolve().parent
ROOT: Final = HERE.parent.parent
TABLE: Final = HERE / "settings.tsv"
OPTION: Final = "backward.match.sparseCases"
CONFIG: Final = ("lakefile.toml", "lean-toolchain", "lake-manifest.json")
#: The projects under scripts/ whose root file is `Measure.lean`, and that require the library.
MEASURES: Final = ("m13", "m14", "m15", "m16", "m17", "m21", "m22", "m23", "m24", "m27", "rep4")
#: Lean and Lake take what they are to do from these too. They would let the caller's shell decide the outcome.
FOREIGN: Final = ("LEAN_PATH", "LEAN_SRC_PATH", "LAKE_ARTIFACT_CACHE", "LAKE_CACHE_DIR", "LEAN_OPTS")


@dataclass(frozen=True)
class Way:
    name: str
    where: str                 # the directory, from the root
    command: tuple[str, ...]
    file: str                  # where the probe is put, from `where`
    first: str = ""            # a line put after the probe's imports


@dataclass(frozen=True)
class Seen:
    option: str
    shapes: tuple[tuple[str, str], ...]


def ways() -> tuple[Way, ...]:
    scratch = "Scratch.lean"
    # `AuditFixtures.lean` is a library root that imports nothing: the probe can take its place.
    out = [
        Way("root: lake build", ".", ("lake", "build", "AuditFixtures"), "AuditFixtures.lean"),
        Way("root: lake lean", ".", ("lake", "lean", scratch), scratch),
        Way("root: lake env lean", ".", ("lake", "env", "lean", scratch), scratch),
        Way("root: lake env lean, a module's own file", ".", ("lake", "env", "lean", "AuditFixtures.lean"), "AuditFixtures.lean"),
        Way("root: lake env lean --run", ".", ("lake", "env", "lean", "--run", scratch), scratch),
        Way("root: lake env lean, other flags", ".", ("lake", "-q", "env", "lean", "-j1", "-M", "6000", "-DmaxErrors=0", scratch), scratch),
        Way("root: lean", ".", ("lean", "--root=.", "-o", "Scratch.olean", scratch), scratch),
        Way("control: lake env lean, false by -D", ".", ("lake", "env", "lean", f"-D{OPTION}=false", scratch), scratch),
        Way("control: lake env lean, false in the file", ".", ("lake", "env", "lean", scratch), scratch, f"set_option {OPTION} false"),
        Way("root: lake lean, true by -D (no effect)", ".", ("lake", "lean", scratch, "--", f"-D{OPTION}=true"), scratch),
        Way("control: lake lean, true in the file", ".", ("lake", "lean", scratch), scratch, f"set_option {OPTION} true"),
    ]
    for m in MEASURES:
        out += [Way(f"{m}: lake build", f"scripts/{m}", ("lake", "build", "+Measure"), "Measure.lean"),
                Way(f"{m}: lake env lean", f"scripts/{m}", ("lake", "env", "lean", "-j1", scratch), scratch)]
    out += [Way("m17: lake lean", "scripts/m17", ("lake", "lean", scratch), scratch),
            Way("nat-recursion: lake build", "scripts/nat-recursion", ("lake", "build", "+NatRecursion"), "NatRecursion.lean"),
            Way("conservativity: lake build", "scripts/conservativity", ("lake", "build", "+RebuildMain"), "RebuildMain.lean")]
    return tuple(out)


def read(output: str) -> Seen:
    lines = re.findall(r"(?:^|: )PROBE\t([^\t\n]+)\t([^\n]+)$", output, re.M)
    option = [v for k, v in lines if k == "option"]
    shapes = tuple((k.removeprefix("shape."), v) for k, v in lines if k.startswith("shape."))
    if len(option) != 1 or not shapes:
        raise SystemExit(f"probe: no answer in\n{output}")
    seen = Seen(option[0], shapes)
    # The option's value and what Lean made of the first match must tell the same.
    if dict(shapes)["rest"].startswith("sparse") != option[0].startswith("true"):
        raise SystemExit(f"probe: the option and the match disagree: {seen}")
    if dict(shapes)["every"] != "full, axioms []":
        raise SystemExit(f"probe: the control, a match with every constructor, isn't plain: {seen}")
    return seen


def try_way(w: Way, tree: Path) -> Seen:
    where = tree / w.where
    text = (HERE / "probe.lean").read_text(encoding="utf-8")
    if w.first:
        text = text.replace("\n/-!", f"\n{w.first}\n\n/-!", 1)
    (where / w.file).write_text(text, encoding="utf-8")
    env = {k: v for k, v in os.environ.items() if k not in FOREIGN}
    r = subprocess.run(w.command, cwd=where, env=env, capture_output=True, text=True, check=False)
    (where / w.file).unlink()
    if r.returncode != 0:
        raise SystemExit(f"probe: {w.name}: exit {r.returncode}\n{r.stdout}{r.stderr}")
    return read(r.stdout + r.stderr)


def configured(where: str) -> str:
    """Whether the project's lakefile sets the option, and to what."""
    m = re.search(rf"^{re.escape(OPTION)} = (\w+)$", (ROOT / where / "lakefile.toml").read_text(encoding="utf-8"), re.M)
    return m[1] if m else "not set"


def table() -> str:
    rows = [("way", "command", "in the lakefile", "option in force", "sparse matches")]
    with tempfile.TemporaryDirectory() as d:
        tree = Path(d)
        for where in sorted({w.where for w in ways()}):
            (tree / where).mkdir(parents=True, exist_ok=True)
            for f in CONFIG:
                # Two projects are for Lean 4.37.1 and are built with 4.36.0 too. The pin of the library stands for all.
                source = ROOT / f if f == "lean-toolchain" else ROOT / where / f
                if source.exists():
                    shutil.copy(source, tree / where / f)
        for w in ways():
            seen = try_way(w, tree)
            sparse = [f"{n} [{s.partition('[')[2]}" for n, s in seen.shapes if s.startswith("sparse")]
            rows.append((w.name, " ".join(w.command) + (f", with `{w.first}`" if w.first else ""), configured(w.where), seen.option,
                         ", ".join(sparse) or "none"))
            print(f"{w.name}: {seen.option}", file=sys.stderr, flush=True)
    return "".join("\t".join(r) + "\n" for r in rows)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    found = table()
    if args.check:
        if found != TABLE.read_text(encoding="utf-8"):
            sys.exit(f"probe: not what {TABLE.name} says:\n{found}")
        print(f"probe: as in {TABLE.name}")
    else:
        print(found, end="")


if __name__ == "__main__":
    main()
