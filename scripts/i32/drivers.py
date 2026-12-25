#!/usr/bin/env python3
"""Step I32: what the setting of `backward.match.sparseCases` changes in each measuring script, apart from time.

    scripts/i32/drivers.py run OUT [NAME ...]     runs each case with the option at `true` and at `false`: OUT/NAME.true, .false
    scripts/i32/drivers.py show OUT               prints the table, tab separated

Needs `lake build` and `lake test`. A case is a script at a small size, with `fresh.lean` at the end of a copy in OUT,
which prints what the script leaves in the environment. The two runs differ in the option alone (`probe.py`
shows that `-D` decides under `lake env lean`). Of the repository, it writes only
`.lake` of the projects under scripts/.

`subject` counts constants that the script measures, `own` those of the script itself: a sparse case split in the
second kind changes how the script is compiled and not what it measures. For a program the C code is compared.
"""

import argparse
import ast
import os
import re
import subprocess
import sys
from collections.abc import Iterable, Mapping
from dataclasses import dataclass, field
from pathlib import Path
from typing import Final

HERE: Final = Path(__file__).resolve().parent
ROOT: Final = HERE.parent.parent
OPTION: Final = "backward.match.sparseCases"
SETTINGS: Final = ("true", "false")
#: How a script refuses to run without the project's setting. The copies run with either, so they leave it out.
REFUSAL: Final = f"unless (← getOptions).getBool `{OPTION} true == false do"
#: A small system for the scripts of the M steps: three unknowns, and guards that a sum refutes.
SYSTEM: Final = {"n": "3", "s": "[([1, -1, 0], -1), ([0, 1, -1], -1), ([-1, 0, 1], -1)]", "v": "[1, 1, 1]", "ls": "[1, 1, 1]",
                 "g": "[⟨1, [1, -1, 0], -1⟩, ⟨2, [0, 1, -1], -1⟩, ⟨3, [-1, 0, 1], -1⟩]", "r": "[0, 0, 0]", "q": "[0, 0, 0]"}


@dataclass(frozen=True)
class Script:
    """A Lean file, elaborated with the census at its end."""
    name: str
    path: str
    env: Mapping[str, str] = field(default_factory=dict)
    where: str = "."


@dataclass(frozen=True)
class Kernel:
    """The text that a `kernel.py` writes: its HEAD, and each of its RUNS once."""
    name: str
    where: str


@dataclass(frozen=True)
class Program:
    """A program, compiled or run by `lean --run`: its C code under both settings."""
    name: str
    where: str
    file: str = "Measure.lean"


Case = Script | Kernel | Program

#: The projects under scripts/ with a program `Measure.lean`.
MEASURES: Final = ("m13", "m14", "m15", "m16", "m17", "m21", "m22", "m23", "m24", "m27", "rep4")
#: What the `kernel.py` scripts write that build their texts in functions. `at500` and the like are names of those scripts.
BUILT: Final[Mapping[str, tuple[str, ...]]] = {
    "m22 kernel": ("decide ((elimBy given at500 {n} (guards {s})).vectors.take 1 = [{v}] ∧ (elimBy given at500 {n} (guards {s})).used.combos = 1)",
                   "decide (elimBy fewest at500 {n} (guards {s}) = .stopped .combos (some 0) 0 ⟨0, 0, 0⟩)"),
    "m24 kernel": ("(match elimEarly nonneg 2 (List.range {n}) (upTo 500) {n} (guards {s}) with"
                   " | .done vs w => decide (vs.take 1 = [{v}] ∧ w = ⟨0, 0, 0⟩) | _ => false)",),
    "m27 kernel": ("(match M27Both.finder (upTo 500) {n} (guards {s}) with"
                   " | .done vs w => decide (vs.take 1 = [{v}] ∧ w = ⟨0, 0, 0⟩) | _ => false)",),
}

CASES: Final[tuple[Case, ...]] = (
    Script("i24 right", "scripts/i24/measure.lean", {"I24_CASE": "right 4", "I24_WARM": "0"}),
    Script("i24 share", "scripts/i24/measure.lean", {"I24_CASE": "share 4", "I24_WARM": "0"}),
    Script("i24 numeral", "scripts/i24/measure.lean", {"I24_CASE": "numeral 3", "I24_WARM": "0"}),
    Script("i24 census", "scripts/i24/census.lean"),
    Script("i26 right", "scripts/i26/measure.lean", {"I26_CASE": "right 4", "I26_WARM": "0"}),
    Script("i26 census", "scripts/i26/census.lean"),
    Script("i28 sites", "scripts/i28/measure.lean", {"I28_CASE": "sites 16"}),
    Script("i28 library", "scripts/i28/measure.lean", {"I28_CASE": "library"}),
    Script("rep2 measure", "scripts/rep2/measure.lean"),
    Script("rep6 measure", "scripts/rep6/measure.lean"),
    Program("rep5 enumerate", ".", "scripts/rep5/enumerate.lean"),
    Program("rep9 enumerate", ".", "scripts/rep9/enumerate.lean"),
    Script("v30 units", "scripts/v30/units.lean"),
    Script("v32 units", "scripts/v32/units.lean"),
    Script("v34 uses", "scripts/v34/uses.lean"),
    Script("i31 census", "scripts/i31/census.lean"),
    Program("rep16 enumerate", ".", "scripts/rep16/enumerate.lean"),
    Program("rep18 enumerate", ".", "scripts/rep18/enumerate.lean"),
    Script("m16 clients", "scripts/m16/Clients.lean", where="scripts/m16"),
    Script("m17 replay", "scripts/m17/Replay.lean", where="scripts/m17"),
    Script("m23 replay", "scripts/m23/Replay.lean", where="scripts/m23"),
    Script("m25 replay", "scripts/m25/Replay.lean"),
    Script("m19 measure", "scripts/m19/Measure.lean"),
    *(Kernel(f"{m} kernel", f"scripts/{m}") for m in ("m13", "m14", "m16", "m17", "m22", "m24", "m27")),
    *(Program(f"{m} program", f"scripts/{m}") for m in MEASURES),
)


def constants(source: Path) -> tuple[str, list[str]]:
    """HEAD and the texts of RUNS, read from the script without running it."""
    texts: list[str] = []
    names: dict[str, str] = {}

    def text_of(e: ast.expr) -> str | None:
        match e:
            case ast.Constant(value=str(v)):
                return v
            case ast.Name(id=n) if n in names:
                return names[n]
            case ast.BinOp(left=a, op=ast.Add(), right=b):
                x, y = text_of(a), text_of(b)
                return None if x is None or y is None else x + y
            case _:
                return None

    for stmt in ast.parse(source.read_text(encoding="utf-8")).body:
        match stmt:
            case ast.Assign(targets=[ast.Name(id=n)], value=value):
                pass
            case ast.AnnAssign(target=ast.Name(id=n), value=ast.expr() as value):
                pass
            case _:
                continue
        if (t := text_of(value)) is not None:
            names[n] = t
        if n == "RUNS":
            texts = [t for e in ast.walk(value) if isinstance(e, ast.expr) and (t := text_of(e)) is not None and "{" in t]
    # A part of a sum of texts is no text of its own.
    whole = [t for t in dict.fromkeys(texts) if not any(t != u and t in u for u in texts)]
    return names.get("HEAD", ""), whole


def kernel_text(k: Kernel) -> str:
    """What `kernel.py` writes, for the small system."""
    head, texts = constants(ROOT / k.where / "kernel.py")
    if not head:
        raise SystemExit(f"{k.name}: no HEAD")
    if k.name in BUILT:
        texts = list(BUILT[k.name])
    if not texts:
        raise SystemExit(f"{k.name}: no texts")
    prefix = 'time 1 "0 0" ' if "k:num" in head else "time "
    fields = SYSTEM | ({"v": "0"} if k.where.endswith("m17") else {})
    return head + "".join(prefix + t.format(**fields) + "\n" for t in texts)


def lean(where: str, setting: str, args: list[str], env: Mapping[str, str], out: Path) -> None:
    r = subprocess.run(["lake", "env", "lean", f"-D{OPTION}={setting}", *args], cwd=ROOT / where, env={**os.environ, **env},
                       capture_output=True, text=True, check=False)
    out.write_text(r.stdout + r.stderr, encoding="utf-8")
    if r.returncode != 0:
        raise SystemExit(f"{out}: exit {r.returncode}\n{(r.stdout + r.stderr)[-3000:]}")


def run(out: Path, cases: tuple[Case, ...]) -> None:
    out.mkdir(parents=True, exist_ok=True)
    built: set[str] = set()
    for c in cases:
        where = c.where
        if where != "." and where not in built:
            subprocess.run(["lake", "build", "+Measure"], cwd=ROOT / where, check=True, capture_output=True)
            built.add(where)
        stem = c.name.replace(" ", "-")
        for setting in SETTINGS:
            to = out / f"{stem}.{setting}"
            if isinstance(c, Program):
                lean(where, setting, ["-DautoImplicit=false", "-c", str(to), c.file], {}, out / f"{stem}.{setting}.log")
            else:
                text = kernel_text(c) if isinstance(c, Kernel) else (ROOT / c.path).read_text(encoding="utf-8").replace(REFUSAL, "unless true do")
                file = out / f"{stem}.lean"
                file.write_text(text + "\n" + (HERE / "fresh.lean").read_text(encoding="utf-8"), encoding="utf-8")
                lean(where, setting, ["-j1", str(file)], {} if isinstance(c, Kernel) else c.env, to)
        print(f"{c.name}: done", file=sys.stderr, flush=True)


def declared(c: Case) -> tuple[str, ...]:
    """The namespaces of a script, and the names that it defines outside them. A `kernel.py` measures all that it writes."""
    text = (ROOT / c.path).read_text(encoding="utf-8") if isinstance(c, Script) else ""
    return tuple(re.findall(r"^(?:namespace|(?:partial )?def) (\S+)", text, re.M))


@dataclass(frozen=True)
class Fresh:
    sparse: frozenset[str]               # the sparse case splits
    axioms: Mapping[str, tuple[str, str]]  # a constant that has a name of its own: `sparse` or `full`, and its axioms


def census(path: Path) -> Fresh:
    sparse, axioms = set(), {}
    for line in path.read_text(encoding="utf-8").splitlines():
        match line.split("\t"):
            case ["SPARSE", n]:
                sparse.add(n)
            case ["FRESH", n, shape, a]:
                axioms[n] = (shape, a)
    if not axioms:
        raise SystemExit(f"{path}: no census")
    return Fresh(frozenset(sparse), axioms)


def show(out: Path, cases: tuple[Case, ...]) -> None:
    print("\t".join(["case", "sparse splits, subject", "sparse splits, own", "subject on another shape", "subject on other axioms",
                     "sparse with the project's option"]))
    for c in cases:
        stem = c.name.replace(" ", "-")
        a, b = (out / f"{stem}.{s}" for s in SETTINGS)
        if not (a.exists() and b.exists()):
            continue
        if isinstance(c, Program):
            x, y = a.read_text(encoding="utf-8").splitlines(), b.read_text(encoding="utf-8").splitlines()
            print(f"{c.name}\tcompiled C: {'the same' if x == y else 'not the same'}, {len(x)} lines")
            continue
        t, f = census(a), census(b)
        mine = declared(c)
        # A program that the lifter made has a lift: all below its name is measured, wherever the script declares it.
        programs = {n.removesuffix(".L") for n in t.axioms if n.endswith(".L")}

        def under(n: str, roots: Iterable[str]) -> bool:
            return any(n == r or n.startswith(r + ".") for r in roots)

        def is_own(n: str) -> bool:
            return under(n, mine) and not under(n, programs)

        shared = [n for n in t.axioms if n in f.axioms and not is_own(n)]
        print("\t".join([c.name, str(sum(not is_own(n) for n in t.sparse)), str(sum(is_own(n) for n in t.sparse)),
                         f"{sum(t.axioms[n][0] != f.axioms[n][0] for n in shared)} of {len(shared)}",
                         f"{sum(t.axioms[n][1] != f.axioms[n][1] for n in shared)} of {len(shared)}", str(len(f.sparse))]))


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("action", choices=("run", "show"))
    parser.add_argument("out", type=Path)
    parser.add_argument("names", nargs="*")
    args = parser.parse_args()
    unknown = set(args.names) - {c.name for c in CASES}
    if unknown:
        parser.error(f"no such case: {', '.join(sorted(unknown))}")
    cases = tuple(c for c in CASES if not args.names or c.name in args.names)
    if args.action == "run":
        run(args.out.resolve(), cases)
    else:
        show(args.out.resolve(), cases)


if __name__ == "__main__":
    main()
