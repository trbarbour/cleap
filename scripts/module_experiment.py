#!/usr/bin/env python3
"""Step I15.1 (doc/TASK-I15.md N1, N2): what Lake builds again after one edit, with and without Lean's modules.

It makes small Lake projects in a temporary directory (Lake's artifact cache off), builds each, does one edit of the
module `A` in a copy, builds the copy, and prints the modules that Lake elaborated again. Two families:

* the chain `C imports B imports A`, all legacy files, all modules, or modules with a legacy `C`;
* a generator: `A` holds the metaprogram, `B` runs it (`meta import A`), `C` imports `B` and `D` imports `C`.

After each edit the outputs are compared with those of a clean build of the edited sources (they must be the same),
and the public file of `A` (`A.olean`) is compared with the one before, part by part. **The rows that spread and why:**
the public file holds the equation lemmas of a definition as soon as one proof in the module asks for them (`simp [f]`,
`rw [f]`, and `unfold f` for a recursive `f`), and an equation lemma states the body, hidden or not. A private lemma
that unfolds `f`, proved without asking for them, keeps the body in: the rows "own lemma" show it.

Usage: scripts/module_experiment.py [--headers]    every row (about a minute); --headers also prints the sources
       scripts/module_experiment.py --self-test    only the rows that matter (N1, T1): a hidden body, an exposed body,
                                                   and a hidden body with a legacy client. The rest may change with Lean.

"Built" is what Lake reports: the module was elaborated and its C code was written. Nothing is linked here.
"""
import argparse
import hashlib
import os
import re
import shutil
import subprocess
import sys
import tempfile
from collections.abc import Mapping
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path
from typing import Final

ROOT: Final = Path(__file__).resolve().parent.parent
BUILT: Final = re.compile(r"Built X\.(\w+)")
WORKERS: Final = min(4, os.cpu_count() or 1)

# The parts of `A` in the chain that the edits change.
HELPER: Final = "1"
BODY: Final = "n * 2"
EXPOSED: Final = "n + 0"
PROOF: Final = "by unfold f; rfl"
ASKS: Final = "by simp [f]"  # a proof that asks for the equation lemma of `f`


@dataclass(frozen=True)
class Setup:
    """A project: the name of its row or column, and the source of each module."""
    name: str
    sources: Mapping[str, str]


@dataclass(frozen=True)
class Trial:
    """One edit of `A`: the project it starts from, and the new source."""
    edit: str
    base: Setup
    edited: str


@dataclass(frozen=True)
class Outcome:
    trial: Trial
    built: tuple[str, ...]
    changed_files: tuple[str, ...]   # the outputs of `A` that differ after the edit
    changed_parts: tuple[str, ...]   # what differs in the public file of `A`


class ExperimentError(RuntimeError):
    pass


def chain_a(module: bool, helper: str = HELPER, body: str = BODY, exposed: str = EXPOSED, proof: str = PROOF) -> str:
    pub = "public " if module else ""
    return "\n".join([
        *(["module"] if module else []),
        f"private def helper : Nat := {helper}",
        f"{pub}def f (n : Nat) : Nat := {body}",
        f"{'@[expose] public ' if module else ''}def g (n : Nat) : Nat := {exposed}",
        f"{pub}theorem f_zero : f 0 = 0 := {proof}", ""])


def chain(name: str, a: bool, b: bool, c: bool, proof: str = PROOF) -> Setup:
    """`a`, `b`, `c`: whether each file is a module. A module can't import a legacy file."""
    assert (a or not b) and (b or not c), "a module that imports a legacy file"

    def head(module: bool, target: str) -> str:
        return f"module\npublic import {target}\n" if module else f"import {target}\n"
    pub = {True: "public ", False: ""}
    return Setup(name, {
        "A": chain_a(a, proof=proof),
        "B": head(b, "X.A") + f"{pub[b]}def b (n : Nat) : Nat := f n\n{pub[b]}theorem b_zero : b 0 = 0 := by unfold b; exact f_zero\n",
        "C": head(c, "X.B") + f"{pub[c]}theorem c_zero : b 0 = 0 := b_zero\n"})


LEGACY: Final = "all legacy"
MODULES: Final = "all modules"
LEGACY_CLIENT: Final = "C legacy"
SETUPS: Final = ((LEGACY, (False, False, False)), (MODULES, (True, True, True)), (LEGACY_CLIENT, (True, True, False)))

HIDDEN_BODY: Final = "a hidden body"
EXPOSED_BODY: Final = "an exposed body"


def chain_trials() -> list[Trial]:
    out: list[Trial] = []
    for name, (a, b, c) in SETUPS:
        plain, asks = chain(name, a, b, c), chain(name, a, b, c, proof=ASKS)
        out += [
            Trial("a private helper", plain, chain_a(a, helper="2")),
            Trial(HIDDEN_BODY, plain, chain_a(a, body="2 * n")),
            Trial(EXPOSED_BODY, plain, chain_a(a, exposed="0 + n")),
            Trial("a proof; no proof asks for an equation lemma of f", plain, chain_a(a, proof="by show 0 * 2 = 0; rfl")),
            Trial("a proof; it asks for one from now on", plain, chain_a(a, proof=ASKS)),
            Trial("a proof; it asked for one and still does", asks, chain_a(a, proof="by rw [f]")),
            Trial("a hidden body, when a proof asks for its equation lemma", asks, chain_a(a, body="2 * n", proof=ASKS)),
        ]
    return out


def own_lemma_a(recursive: bool, two: str = "2") -> str:
    """`A` with a private lemma that states what `f` is, proved without the equation lemmas of `f`."""
    body, says, proof = ((f"\n  | 0 => 0\n  | n + 1 => f n + {two}", f"f (n + 1) = f n + {two}", "rfl") if recursive
                         else (f" fun n => n * {two}", f"f n = n * {two}", "by unfold f; rfl"))
    zero = "private theorem f_nil : f 0 = 0 := rfl\n" if recursive else ""
    return (f"module\npublic def f : Nat → Nat{'' if recursive else ' :='}{body}\n{zero}"
            f"private theorem f_def (n : Nat) : {says} := {proof}\n"
            f"public theorem f_zero : f 0 = 0 := by simp [{'f_nil' if recursive else 'f_def'}]\n"
            f"public theorem f_two : 0 ≤ f 2 := by simp [f_def]\n")


def own_lemma_trials() -> list[Trial]:
    """What stops the wave again, and the recursive case where `unfold` asks for the equation lemmas too."""
    client = {m: chain(MODULES, True, True, True).sources[m] for m in ("B", "C")}
    out: list[Trial] = []
    for name, recursive in (("all modules, own lemma", False), ("all modules, own lemma, recursive f", True)):
        out.append(Trial(HIDDEN_BODY, Setup(name, {"A": own_lemma_a(recursive), **client}), own_lemma_a(recursive, "3")))

    def unfolds(two: str) -> str:
        return own_lemma_a(True, two) + "private theorem again : f 0 = 0 := by unfold f; rfl\n"
    out.append(Trial(HIDDEN_BODY, Setup("the same, and one proof unfolds f", {"A": unfolds("2"), **client}), unfolds("3")))
    return out


def generator_a(value: str = "5", other: str = "1") -> str:
    """The value the generator emits, and a part of its body that doesn't reach its output."""
    return ("module\npublic import Lean\nopen Lean Elab Term\n"
            f"meta def value : Nat := (List.range {other}).length * 0 + {value}\n"
            "elab \"gen%\" : term => return mkNatLit value\n"
            "public theorem law : 0 + 0 = 0 := rfl\n")


def generator(name: str, imports: str = "meta import X.A", pre: str = "", user: str = "public theorem b_pos : 0 < b := by decide") -> Setup:
    return Setup(name, {
        "A": generator_a(),
        "B": (f"module\n{imports}\n{pre}public def b : Nat := gen%\n{user}\n"),
        "C": "module\npublic import X.B\npublic theorem c_eq : b = b := rfl\n",
        "D": "module\npublic import X.C\npublic theorem d_eq : b = b := c_eq\n"})


def generator_trials() -> list[Trial]:
    hidden = generator("meta import, hidden body", user="public theorem b_eq : b = b := rfl")
    exposed = generator("meta import, exposed body", pre="@[expose] ")
    again = generator("public meta import, hidden body", imports="public meta import X.A", user="public theorem b_eq : b = b := rfl")
    laws = Setup("B uses only a law of A", {
        "A": generator_a(), "B": "module\npublic import X.A\npublic theorem b_eq : 0 + 0 = 0 := law\n"})
    same, other = "the generator; its output is the same", "the generator; its output changes"
    return [Trial(e, s, generator_a(value=v, other=o))
            for s in (hidden, exposed, again, laws) for e, v, o in ((same, "5", "2"), (other, "6", "1"))]


def environment() -> dict[str, str]:
    """This process's environment without Lake's and Lean's paths and cache: the scratch project stands alone."""
    return {k: v for k, v in os.environ.items() if not k.startswith(("LAKE", "LEAN_")) and k != "ELAN_TOOLCHAIN"}


def write_project(dir_: Path, sources: Mapping[str, str]) -> None:
    (dir_ / "X").mkdir(parents=True)
    globs = ", ".join(f'"X.{m}"' for m in sources)
    (dir_ / "lakefile.toml").write_text(
        f'name = "x"\ndefaultTargets = ["X"]\n[[lean_lib]]\nname = "X"\nglobs = [{globs}]\n'
        "leanOptions = { experimental.module = true }\n")
    shutil.copy(ROOT / "lean-toolchain", dir_ / "lean-toolchain")
    for m, text in sources.items():
        (dir_ / "X" / f"{m}.lean").write_text(text)


def build(dir_: Path) -> tuple[str, ...]:
    """Builds the project; the modules that Lake elaborated, in alphabetical order."""
    r = subprocess.run(["lake", "build", "-v"], cwd=dir_, env=environment(), text=True, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT)
    if r.returncode != 0:
        raise ExperimentError(f"a scratch project doesn't build:\n{r.stdout}")
    return tuple(sorted(set(BUILT.findall(r.stdout))))


def outputs(dir_: Path) -> dict[str, str]:
    """The hash of each output that an importer can read: `.olean`, `.olean.server`, `.olean.private`, `.ir`."""
    lib = dir_ / ".lake" / "build" / "lib" / "lean" / "X"
    return {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(lib.iterdir())
            if p.name.endswith((".olean", ".olean.server", ".olean.private", ".ir"))}


def public_parts(dir_: Path) -> dict[str, str]:
    """The parts of A's public file: `kind name` to the hash of its content."""
    r = subprocess.run(["lean", "--run", str(ROOT / "scripts" / "public-file.lean"),
                        str(dir_ / ".lake" / "build" / "lib" / "lean" / "X" / "A.olean")],
                       cwd=dir_, env=environment(), text=True, capture_output=True)
    if r.returncode != 0:
        raise ExperimentError(f"public-file.lean: {r.stdout}{r.stderr}")
    return dict(line.rsplit(" ", 1) for line in r.stdout.splitlines())


def differences(old: Mapping[str, str], new: Mapping[str, str]) -> tuple[str, ...]:
    return tuple([f"+ {k}" for k in new if k not in old] + [f"- {k}" for k in old if k not in new] +
                 [f"~ {k}" for k in new if k in old and old[k] != new[k]])


def run_trial(trial: Trial, base: Path, dir_: Path, thorough: bool) -> Outcome:
    shutil.copytree(base, dir_)
    if trial.edited == trial.base.sources["A"]:
        raise ExperimentError(f"{trial.edit}: the edit changes nothing")
    (dir_ / "X" / "A.lean").write_text(trial.edited)
    built = build(dir_)
    if "A" not in built:
        raise ExperimentError(f"{trial.edit}: Lake didn't build the edited module; its messages may have changed")
    old, new = outputs(base), outputs(dir_)
    changed = tuple(k for k in new if k.startswith("A.") and old.get(k) != new[k])
    if not thorough:
        return Outcome(trial, built, changed, ())
    clean = dir_.with_name(dir_.name + "-clean")
    write_project(clean, {**trial.base.sources, "A": trial.edited})
    build(clean)
    if (stale := differences(outputs(clean), new)):
        raise ExperimentError(f"{trial.edit} ({trial.base.name}): the outputs differ from a clean build's: {stale}")
    return Outcome(trial, built, changed, differences(public_parts(base), public_parts(dir_)))


def run(trials: list[Trial], thorough: bool) -> list[Outcome]:
    with tempfile.TemporaryDirectory(prefix="module-experiment-") as tmp, ThreadPoolExecutor(WORKERS) as pool:
        bases: dict[int, Path] = {}
        for t in trials:
            bases.setdefault(id(t.base), Path(tmp) / f"base{len(bases)}")

        def make(t: Trial) -> None:
            write_project(bases[id(t.base)], t.base.sources)
            if (built := build(bases[id(t.base)])) != tuple(sorted(t.base.sources)):
                raise ExperimentError(f"{t.base.name}: a first build built {built}")
        list(pool.map(make, {id(t.base): t for t in trials}.values()))
        return list(pool.map(lambda it: run_trial(it[1], bases[id(it[1].base)], Path(tmp) / f"trial{it[0]}", thorough),
                             enumerate(trials)))


def self_test() -> None:
    """T1. The expected sets are the ones that a migration relies on (doc/reports/REPORT-I15.md)."""
    expected = {(HIDDEN_BODY, LEGACY): "ABC", (HIDDEN_BODY, MODULES): "A", (HIDDEN_BODY, LEGACY_CLIENT): "AC",
                (EXPOSED_BODY, LEGACY): "ABC", (EXPOSED_BODY, MODULES): "ABC", (EXPOSED_BODY, LEGACY_CLIENT): "ABC"}
    outcomes = run([t for t in chain_trials() if (t.edit, t.base.name) in expected], thorough=False)
    if len(outcomes) != len(expected):
        raise ExperimentError(f"{len(outcomes)} trials for {len(expected)} expected rows")
    wrong = [f"{o.trial.edit}, {o.trial.base.name}: built {' '.join(o.built)}, expected {' '.join(want)}"
             for o in outcomes if o.built != tuple(want := expected[o.trial.edit, o.trial.base.name])]
    if wrong:
        raise ExperimentError("; ".join(wrong))
    print(f"module_experiment: {len(expected)} rows as expected")


def report(outcomes: list[Outcome], headers: bool) -> None:
    version = subprocess.run(["lean", "--version"], cwd=ROOT, text=True, capture_output=True, check=True).stdout.strip()
    print(f"{version}\nexperimental.module = true; artifact cache off; every edit is of A; each outcome equals a clean build\n")
    for o in outcomes:
        print(f"{o.trial.base.name:35} | {o.trial.edit:56} | built again: {' '.join(o.built)}")
        print(f"{'':35} |   outputs of A that changed: {', '.join(o.changed_files) or 'none'}")
        for p in o.changed_parts:
            print(f"{'':35} |   public file: {p}")
    if headers:
        for s in {o.trial.base.name: o.trial.base for o in outcomes}.values():
            for m, text in s.sources.items():
                print(f"\n== {s.name}: {m}\n{text}", end="")


def main() -> int:
    ap = argparse.ArgumentParser(description="What Lake builds again after one edit, with and without modules.")
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--headers", action="store_true")
    args = ap.parse_args()
    try:
        if args.self_test:
            self_test()
        else:
            report(run(chain_trials() + own_lemma_trials() + generator_trials(), thorough=True), args.headers)
    except ExperimentError as e:
        print(f"module_experiment: {e}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
