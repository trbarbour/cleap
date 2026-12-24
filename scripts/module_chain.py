#!/usr/bin/env python3
"""What Lake builds again after one edit of the converted files (TASK-I18 T2, TASK-I20 T2, TASK-I22 T4).

It copies the modules on the way from `KicsLean.Linear` to the closers, those from `KicsLean.Core` to
`KicsLean.Equality` with what they import, and six clients, to a project of their own (Lake's artifact cache off),
builds it, and tries each edit of `EDITS` in a copy. An edit of a hidden body must build the edited module and no other,
but for a client that runs the code (`Cleap.Tests.I18Run`, `I20Run`, `I22Run`), when the compiled code changes; one of an
exposed body, or of a law's statement, every module that depends on it. The outputs must equal those of a clean build of
the edited sources, so a build that stopped too early is found.

An edit names a piece of the source. When that text changes, change the edit here too.

Usage: scripts/module_chain.py      (about a minute)
Exit: 0 as expected; 1 not; 2 the project or an edit can't be used
"""
import hashlib
import os
import re
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path
from typing import Final

import lean_header

ROOT: Final = Path(__file__).resolve().parent.parent
CLIENTS: Final = ("Cleap.Tests.I18Client", "Cleap.Tests.I20Client", "Cleap.Tests.I22Client")    # use the laws
RUNS: Final = ("Cleap.Tests.I18Run", "Cleap.Tests.I20Run", "Cleap.Tests.I22Run")             # run the code
BUILT: Final = re.compile(r"Built ((?:KicsLean|Cleap)\.[\w.]+)")


@dataclass(frozen=True)
class Edit:
    what: str
    module: str
    old: str
    new: str
    reaches: str    # what is built again, beside the module: NOTHING, CODE or ALL


NOTHING: Final = "nothing: the compiled code is the same too"
CODE: Final = "the clients above that run the code"
ALL: Final = "every module above"


EDITS: Final = (
    Edit("a hidden body, at the bottom", "KicsLean.Linear", "⟨(List.replicate x 0) ++ [1], 0⟩\n",
         "⟨(List.replicate x 0) ++ [1], 0 + 0⟩\n", CODE),
    Edit("a hidden checker", "KicsLean.Linear", "Bool := Γ.all fun a => decide (a.holds (envOf m))",
         "Bool := (id Γ).all fun a => decide (a.holds (envOf m))", NOTHING),
    Edit("a hidden body, in the middle", "KicsLean.RefSolver", "Nat := 2 * (2 * r + 3) ^ storeWidth Γ",
         "Nat := (2 * r + 3) ^ storeWidth Γ * 2", CODE),
    Edit("a hidden body, at the top", "KicsLean.ExtremalCloser", "if u < u₀ then some (i, m, u)",
         "if u + 1 ≤ u₀ then some (i, m, u)", CODE),
    Edit("an exposed body", "KicsLean.Solver", "  | unresolved _ => true\n  | _ => false",
         "  | closed => false\n  | model _ _ => false\n  | unresolved _ => true", ALL),
    Edit("a law's statement", "KicsLean.Linear", "∃ v k, CombVal Γ c v ∧ 0 < k ∧ ∀ ρ, v ρ = k",
         "∃ v k, CombVal Γ c v ∧ 1 ≤ k ∧ ∀ ρ, v ρ = k", ALL),
    Edit("a private proof", "KicsLean.Core", "  | 0 => rfl\n  | n + 1 => beq_nat n",
         "  | 0 => Eq.refl _\n  | n + 1 => id (beq_nat n)", NOTHING),
    Edit("a private implementation", "KicsLean.Core", "def split (s : Supply) : Supply × Supply := (0 :: s, 1 :: s)",
         "def split (s : Supply) : Supply × Supply := (List.cons 0 s, [1] ++ s)", CODE),
    Edit("a public law", "KicsLean.Core", "theorem root_eq : root = [] := by rfl",
         "theorem root_eq : [] = root := by rfl", ALL),
    Edit("a hidden body of the unifier", "KicsLean.Lifted", "  | bs => .guard g (.bind bs.reverse) .true",
         "  | bs => .guard g (.bind (bs.reverseAux [])) .true", CODE),
    Edit("a hidden body of the meaning", "KicsLean.Meaning", "= some (σ i).arity then some (σ i).index else none",
         "= some (σ i).args.length then some (σ i).index else none", CODE),
    Edit("a public theorem's proof", "KicsLean.Meaning", "  | bind bs => exact h\n  | atom a => cases h",
         "  | bind bs => exact id h\n  | atom a => cases h", NOTHING),
    Edit("a private lemma's proof", "KicsLean.Equality", "outcome_top s.id (unifyK_outcome hσ a b",
         "outcome_top s.id (unifyK_outcome (id hσ) a b", NOTHING),
    Edit("a public law of the meaning", "KicsLean.Meaning", "{β : Type} (v : β) : ofOption (some v) = value v",
         "{β : Type} (w : β) : ofOption (some w) = value w", ALL),
)


class ChainError(RuntimeError):
    pass


def path_of(module: str) -> Path:
    return Path(*module.split(".")).with_suffix(".lean")


def closure(tops: tuple[str, ...]) -> dict[str, tuple[str, ...]]:
    """The modules of ours that `tops` reach, each with its imports of ours. All must have a `module` header."""
    out: dict[str, tuple[str, ...]] = {}
    todo = list(tops)
    while todo:
        m = todo.pop()
        if m in out:
            continue
        header = lean_header.parse((ROOT / path_of(m)).read_text(encoding="utf-8"))
        if not header.is_module:
            raise ChainError(f"{m} has no `module` header, and a client depends on it")
        out[m] = tuple(sorted({i for i in header.modules() if (ROOT / path_of(i)).exists()}))
        todo += out[m]
    return out


def above(graph: dict[str, tuple[str, ...]], module: str) -> frozenset[str]:
    """`module` and all that depends on it."""
    found = {module}
    while more := {m for m, imports in graph.items() if m not in found and found & set(imports)}:
        found |= more
    return frozenset(found)


def environment() -> dict[str, str]:
    return {k: v for k, v in os.environ.items() if not k.startswith(("LAKE", "LEAN_")) and k != "ELAN_TOOLCHAIN"}


def write_project(dir_: Path, graph: dict[str, tuple[str, ...]]) -> None:
    dir_.mkdir()
    globs = ", ".join(f'"{m}"' for m in sorted(graph))
    (dir_ / "lakefile.toml").write_text('name = "chain"\ndefaultTargets = ["Chain"]\n[leanOptions]\nautoImplicit = false\n'
                                        f'[[lean_lib]]\nname = "Chain"\nroots = []\nglobs = [{globs}]\n')
    shutil.copy(ROOT / "lean-toolchain", dir_ / "lean-toolchain")
    for m in graph:
        (dir_ / path_of(m)).parent.mkdir(parents=True, exist_ok=True)
        shutil.copy(ROOT / path_of(m), dir_ / path_of(m))


def build(dir_: Path) -> frozenset[str]:
    r = subprocess.run(["lake", "build", "-v"], cwd=dir_, env=environment(), text=True, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT)
    if r.returncode != 0:
        raise ChainError(f"a project doesn't build:\n{r.stdout[-4000:]}")
    return frozenset(BUILT.findall(r.stdout))


def outputs(dir_: Path) -> dict[str, str]:
    lib = dir_ / ".lake" / "build" / "lib" / "lean"
    return {str(p.relative_to(lib)): hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(lib.rglob("*"))
            if p.name.endswith((".olean", ".olean.server", ".olean.private", ".ir"))}


def apply(edit: Edit, dir_: Path) -> None:
    p = dir_ / path_of(edit.module)
    text = p.read_text(encoding="utf-8")
    if text.count(edit.old) != 1:
        raise ChainError(f"{edit.what}: {edit.module} holds the text {edit.old!r} {text.count(edit.old)} times, not once; "
                         "its source has changed, so change the edit in scripts/module_chain.py")
    p.write_text(text.replace(edit.old, edit.new), encoding="utf-8")


def trial(edit: Edit, graph: dict[str, tuple[str, ...]], base: Path, dir_: Path) -> str | None:
    """What is wrong with the edit's outcome, if anything is."""
    shutil.copytree(base, dir_)
    apply(edit, dir_)
    built = build(dir_)
    expected = {ALL: above(graph, edit.module), CODE: (above(graph, edit.module) & frozenset(RUNS)) | {edit.module},
                NOTHING: frozenset({edit.module})}[edit.reaches]
    clean = dir_.with_name(dir_.name + "-clean")
    write_project(clean, graph)
    apply(edit, clean)
    build(clean)
    print(f"{edit.what} ({edit.module}): built {' '.join(sorted(built))}")
    if outputs(dir_) != outputs(clean):
        return f"{edit.what}: the outputs differ from a clean build's"
    if built != expected:
        return f"{edit.what}: built {sorted(built)}, expected {sorted(expected)}"
    return None


def main() -> int:
    try:
        graph = closure(CLIENTS + RUNS)
        for edit in EDITS:
            if edit.module not in graph:
                raise ChainError(f"{edit.what}: no client depends on {edit.module}")
        with tempfile.TemporaryDirectory(prefix="module-chain-") as tmp, ThreadPoolExecutor(min(4, os.cpu_count() or 1)) as pool:
            base = Path(tmp) / "base"
            write_project(base, graph)
            if (built := build(base)) != frozenset(graph):
                raise ChainError(f"a first build built {sorted(built)}, not {sorted(graph)}")
            wrong = [w for w in pool.map(lambda it: trial(it[1], graph, base, Path(tmp) / f"trial{it[0]}"), enumerate(EDITS)) if w]
    except (ChainError, lean_header.HeaderError) as e:
        print(f"module_chain: {e}", file=sys.stderr)
        return 2
    for w in wrong:
        print(f"module_chain: {w}", file=sys.stderr)
    if not wrong:
        print(f"module_chain: {len(EDITS)} edits over {len(graph)} modules, each as expected and equal to a clean build")
    return 1 if wrong else 0


if __name__ == "__main__":
    sys.exit(main())
