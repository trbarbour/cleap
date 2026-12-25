#!/usr/bin/env python3
"""Step CAF5: the proposed migration, one step at a time, on a checkout that is given (doc/reports/REPORT-CAF5.md).

    python3 agda/caf5/migrate.py CHECKOUT move        CA11F's Program goes to clients/, with what names it
    python3 agda/caf5/migrate.py CHECKOUT inventory   a line for each file without one, in the inventory file of its step
    python3 agda/caf5/migrate.py CHECKOUT activate    applies activation.patch

Each step changes files and commits nothing. A step that finds something other than it expects changes nothing and ends with
2. `inventory` knows the drivers and the support of the baseline fc304421. For any other it ends with 2 and names the
file: its class and its reason are for a reviewer, who adds them to REVIEWED. The core roots are proposals too, which the
audit checks.
"""
from __future__ import annotations

import importlib.util
import re
import subprocess
import sys
from collections import defaultdict
from pathlib import Path
from types import ModuleType
from typing import Final

sys.dont_write_bytecode = True
HERE: Final = Path(__file__).resolve().parent
OLD: Final = "agda/ca11f/Program.agda"
NEW: Final = "agda/clients/CA11F/Program.agda"

# Every place that names the module or its path, with the text to replace, which must be there exactly once.
EDITS: Final[tuple[tuple[str, str, str], ...]] = (
    (NEW, "-- It isn't one of the study's modules: like CA10F.Program it reaches Agda.Builtin.Strict. No proof is imported.\nmodule Program where",
     "-- It is executable support, not core: like CA10F.Program it reaches Agda.Builtin.Strict. No proof is imported.\nmodule CA11F.Program where"),
    ("agda/ca11f/Main.agda", "-- runs is `Program.program`.", "-- runs is `CA11F.Program.program`."),
    ("agda/ca11f/Main.agda", "open import Program using (program)", "open import CA11F.Program using (program)"),
    ("agda/ca11f/resume.py", "what Program.agda reaches, as", "what CA11F.Program reaches, as"),
    ("agda/ca11f/resume.py", 'if own != ["Machine"] or', 'if own != ["Machine", "Program"] or'),
    ("agda/ca11f/resume.py", "of this step's modules CA11F.Machine alone, and no proof", "of this step's modules CA11F.Machine and CA11F.Program, and no proof"),
    ("agda/ca11f/resume.py", 'SUPPORT: Final = {"Program", ', 'SUPPORT: Final = {"CA11F.Program", '),
    ("agda/ca11f/resume.py", """"Program.agda"], cwd=root / "ca11f",""", """"CA11F/Program.agda"], cwd=root / "clients","""),
    ("agda/ca11f/resume.py", 'if "Program" not in names.values()', 'if "CA11F.Program" not in names.values()'),
    ("agda/ca11f/resume.py", """for part in ("src", "clients", "ca11f") if (file :=""", """for part in ("src", "clients") if (file :="""),
    ("agda/ca11f/resume.py", """next(file for part in ("clients", "ca11f") if (file := root / part / (module.replace(".", "/") + ".agda")).exists()).read_text()""",
     """(root / "clients" / (module.replace(".", "/") + ".agda")).read_text()"""),
)

# The files whose kind or reason can't be read from the path and the options.
REVIEWED: Final[dict[str, tuple[str, str]]] = {
    "ca11c/Main.agda": ("driver", "the stores and joins of step CA11C as a program"),
    "ca11d/Main.agda": ("driver", "CA11D.Routes.program as a program"),
    "ca11f/Main.agda": ("driver", "CA11F.Program as a program"),
    "ca11h/Main.agda": ("driver", "CA11H.Program as a program"),
    "clients/CA11F/Program.agda": ("support-root", "forces the number of slices and the most items pending; what ca11f/resume.py measures"),
    "clients/CA11H/Program.agda": ("support-root", "adds up the answers with CA10F.Program's totals; what ca11h/run.py measures"),
}


class Stop(Exception):
    """The checkout isn't what this step expects."""


def gate_of(checkout: Path) -> ModuleType:
    """The checkout's own gate, so that its rules decide."""
    spec = importlib.util.spec_from_file_location("gate", checkout / "agda/caf3/gate.py")
    if not spec or not spec.loader:
        raise Stop("the checkout has no gate")
    module = importlib.util.module_from_spec(spec)
    sys.modules["gate"] = module
    spec.loader.exec_module(module)
    return module


def move(checkout: Path) -> str:
    if not (checkout / OLD).is_file() or (checkout / NEW).exists():
        raise Stop(f"{OLD} isn't there, or {NEW} is there already")
    texts: dict[str, str] = {}
    for path, old, new in EDITS:
        text = texts.get(path) or (checkout / (OLD if path == NEW else path)).read_text()
        if text.count(old) != 1:
            raise Stop(f"{path} has {text.count(old)} times {old!r}")
        texts[path] = text.replace(old, new)
    (checkout / OLD).unlink()
    for path, text in texts.items():
        (checkout / path).write_text(text)
    return f"{OLD} is now {NEW}, and {len(texts) - 1} files that name it are changed"


def support_below(agda: Path, path: str, support: set[str]) -> bool:
    """Whether a module imports Strict or a support module, by its text. Only a hint for the reviewer: the audit decides."""
    names = set(re.findall(r"^\s*(?:open +)?import +([\w.]+)", (agda / path).read_text(), re.M))
    return bool(names & (support | {"Agda.Builtin.Strict"}))


def inventory(checkout: Path) -> str:
    agda = checkout / "agda"
    gate = gate_of(checkout)
    have, twice = gate.read_inventory(gate.tsv_files(agda / gate.INVENTORY))
    options, unread = gate.scan(agda)
    if twice or unread:
        raise Stop("; ".join(twice + unread))
    support = {p.removeprefix("clients/").removesuffix(".agda").replace("/", ".") for p in
               [q for q, e in have.items() if gate.CLASS.get(e.kind) == "support"] + [q for q, (kind, _) in REVIEWED.items() if kind.startswith("support")]}
    lines: dict[str, list[str]] = defaultdict(list)
    open_: list[str] = []
    for path in sorted(options.keys() - have.keys()):
        fits = [k for k in gate.KINDS if k not in ("core", "support", "support-root") and gate.misplaced(gate.Entry(k, path, options[path])) is None]
        kind, reason = REVIEWED.get(path) or (fits[0] if len(fits) == 1 else "", "")
        if kind == "refused":
            found = re.search(r"^-- expect: (\S+)$", (agda / path).read_text(), re.M)
            reason = f"Agda must refuse it: {found[1]}" if found else ""
        step = re.search(r"(?:^|/)(ca\d+[a-z]|caf\d+)/", path, re.I)
        if not kind:
            open_.append(f"{path}: no kind fits its place and its options")
        elif not reason and kind not in gate.WITHOUT_REASON:
            open_.append(f"{path}: {kind}, but why?")
        elif kind == "core-root" and support_below(agda, path, support):
            open_.append(f"{path}: it imports Strict or executable support, so it can't be core")
        elif not step:
            open_.append(f"{path}: of which step?")
        else:
            lines[step[1].upper()].append("\t".join(filter(None, (kind, path, options[path], reason))) + "\n")
    for name in lines:
        if (agda / gate.INVENTORY / f"{name}.tsv").exists():
            open_.append(f"{name}.tsv is there already: add to it by hand: {''.join(lines[name])!r}")
    if open_:
        raise Stop("a reviewer must decide:\n  " + "\n  ".join(open_))
    for name, ls in lines.items():
        (agda / gate.INVENTORY / f"{name}.tsv").write_text(f"# Step {name}. ../gate.py explains the kinds.\n" + "".join(ls))
    return f"{sum(map(len, lines.values()))} lines in {' '.join(f'{n}.tsv' for n in sorted(lines))}"


def activate(checkout: Path) -> str:
    done = subprocess.run(["git", "apply", str(HERE / "activation.patch")], cwd=checkout, capture_output=True, text=True)
    if done.returncode != 0:
        raise Stop(f"activation.patch doesn't apply: {done.stderr}")
    return "activation.patch is applied"


STEPS: Final = {"move": move, "inventory": inventory, "activate": activate}


def main() -> int:
    if len(sys.argv) != 3 or sys.argv[2] not in STEPS or not (Path(sys.argv[1]) / "agda/caf3/gate.py").is_file():
        print(f"usage: migrate.py CHECKOUT {'|'.join(STEPS)}", file=sys.stderr)
        return 2
    try:
        print(f"{sys.argv[2]}: {STEPS[sys.argv[2]](Path(sys.argv[1]).resolve())}")
        return 0
    except Stop as e:
        print(f"{sys.argv[2]}: nothing changed: {e}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
