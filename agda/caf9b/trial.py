#!/usr/bin/env python3
"""What one import of all roots checks that two separate ones don't, and the reverse (step CAF9B, doc/reports/REPORT-CAF9B.md).

    trial.py cases                     small studies, made here: the collector of CAF3 on all roots together, in both orders,
                                       and on each part by itself. A minute
    trial.py whole DIRECTORY ROOTS1 ROOTS2
                                       the whole study: all roots together, each part by itself, what the interfaces say, and
                                       a last import of all roots over the parts' interfaces. ROOTS1 and ROOTS2 are files
                                       with a root on each line. A run that is in DIRECTORY already is used if it had the same
                                       sources and roots, and passed
Exit codes: 0 as expected, 1 not. It needs Nix, and works on copies.
"""
from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from collections.abc import Mapping, Sequence
from concurrent.futures import ThreadPoolExecutor
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Final

HERE: Final = Path(__file__).resolve().parent
AGDA: Final = HERE.parent
sys.path.insert(0, str(AGDA / "caf3"))
sys.dont_write_bytecode = True

import gate                                 # noqa: E402
from gate import Evidence, NoVerdict        # noqa: E402

PRAGMA: Final = "{-# OPTIONS --safe --cubical-compatible #-}\n"
TOP: Final = "CLeaPAuditedRoots"
# Agda loads these before any other module, so no import says that a module uses them.
ALWAYS: Final = frozenset({"Agda.Primitive", "Agda.Primitive.Cubical"})


@dataclass(frozen=True)
class Tools:
    agda: str
    reader: str
    collect: str
    mentions: str

    @property
    def prim(self) -> Path:
        out = subprocess.run([self.agda, "--print-agda-data-dir"], capture_output=True, text=True, check=True).stdout
        return Path(out.strip()) / "lib/prim"


def tools() -> Tools:
    def of(shell: Path, command: str) -> list[str]:
        return subprocess.run(["nix-shell", "--pure", str(shell), "--run", command], capture_output=True, text=True, check=True).stdout.split()
    agda, compilers, collect = of(AGDA / "caf3/toolchain.nix", 'echo "$PILOT" "$COMPILERS"; type -p collect')
    [mentions] = of(HERE / "toolchain.nix", "type -p mentions")
    return Tools(agda, f"{compilers}/pin/reader", collect, mentions)


# The two ways, on a small study.

@dataclass(frozen=True)
class Case:
    """`joint` and `turned`: Agda's error when all roots are imported in the order given, and with the parts exchanged; nothing
    if there is evidence. `apart`: the same for each part by itself. `differ`: modules of which the two ways say different things."""
    name: str
    modules: Mapping[str, str]
    parts: tuple[tuple[str, ...], tuple[str, ...]]
    joint: str = ""
    turned: str = ""
    apart: tuple[str, str] = ("", "")
    last: str = ""                      # the same for one import over the interfaces that the parts made, if both passed
    borrowed: tuple[str, ...] = ()      # what the interfaces of the joint run show: modules that use what they don't import


BOX: Final = "data Box {A : Set} (x : A) : Set where\n  box : Box x\n"
UNIT: Final = "record One : Set where\n{-# BUILTIN UNIT One #-}\n"
BOOL: Final = "data Two : Set where\n  yes no : Two\n{-# BUILTIN BOOL Two #-}\n"
FORCE: Final = "open import Agda.Primitive\nprimitive primForce : ∀ {a b} {A : Set a} {B : A → Set b} (x : A) → (∀ x → B x) → B x\n"
CLASS: Final = "data D : Set where\n  d : D\nrecord C (A : Set) : Set where\n  field get : A\nopen C {{...}} public\n"
GIVES: Final = "open import Class\ninstance\n  i : C D\n  i .C.get = d\n"
WANTS: Final = "open import Class\nx : D\nx = get\n"
NAT: Final = "open import Agda.Builtin.Nat\nn : Nat\nn = 1\n"
OTHER: Final = """open import Agda.Builtin.Nat
open import Agda.Builtin.Unit
open import Agda.Builtin.FromNat
instance
  num : Number Nat
  num .Number.Constraint _ = ⊤
  num .Number.fromNat n = suc n
n : Nat
n = 1
"""
BORROWS: Final = BOX + "b = box {x = 3}\n"          # a number whose type nobody names

CASES: Final[tuple[Case, ...]] = (
    # The same either way.
    Case("two modules that have nothing in common", {"A": BOX, "B": BOX}, (("A",), ("B",))),
    Case("a module that both import", {"Low": NAT, "A": "open import Low\na = n\n", "B": "open import Low\nb = n\n"}, (("A",), ("B",))),
    Case("one part has no root", {"A": NAT}, (("A",), ())),
    Case("a false statement in one part", {"A": NAT, "B": "open import Agda.Builtin.Nat\nopen import Agda.Builtin.Equality\nw : 1 ≡ 2\nw = refl\n"}, (("A",), ("B",)),
         "[UnequalTerms]", "[UnequalTerms]", ("", "[UnequalTerms]")),
    Case("two modules that import each other, one in each part", {"A": "import B\n", "B": "import A\n"}, (("A",), ("B",)), "[CyclicModuleDependency]", "[CyclicModuleDependency]", ("[CyclicModuleDependency]",) * 2),
    Case("a module inside a file, and a file of the same name", {"X.A": "module B where\n  data T : Set where\n", "X.A.B": BOX}, (("X.A",), ("X.A.B",))),
    Case("an instance that only the other part has isn't found", {"Class": CLASS, "A": GIVES, "B": WANTS}, (("A",), ("B",)), "[InstanceNoCandidate]", "[InstanceNoCandidate]", ("", "[InstanceNoCandidate]")),
    Case("two instances for the same type don't meet", {"Class": CLASS, "A": GIVES, "J": GIVES, "B": "open import J\n" + WANTS}, (("A",), ("B",))),
    Case("numbers with another meaning in one part", {"A": OTHER, "B": NAT}, (("A",), ("B",))),
    # Together Agda refuses, apart it doesn't.
    Case("two modules bind the same builtin", {"A": UNIT, "B": UNIT}, (("A",), ("B",)), "[DuplicateBuiltinBinding]", "[DuplicateBuiltinBinding]", last="[DuplicateBuiltinBinding]"),
    Case("a module binds a builtin, and Agda's own module for it is in the other part", {"A": UNIT, "B": "open import Agda.Builtin.Unit\n"}, (("A",), ("B",)), "[DuplicateBuiltinBinding]", "[DuplicateBuiltinBinding]", last="[DuplicateBuiltinBinding]"),
    Case("two modules declare the same primitive", {"A": FORCE, "B": FORCE}, (("A",), ("B",)), "[DuplicatePrimitiveBinding]", "[DuplicatePrimitiveBinding]"),
    Case("a valid pair: two modules bind different builtins", {"A": UNIT, "B": BOOL}, (("A",), ("B",))),
    Case("a valid pair: both parts have the module that binds", {"Low": UNIT, "A": "open import Low\n", "B": "open import Low\n"}, (("A",), ("B",))),
    # Together Agda accepts, in one order, what it refuses apart.
    Case("a number, where only the other part imports the type of numbers", {"A": NAT, "B": BORROWS}, (("A",), ("B",)), "", "[NoBindingForBuiltin]", ("", "[NoBindingForBuiltin]"), borrowed=("B",)),
    Case("the same with a text", {"A": "open import Agda.Builtin.String\n", "B": BOX + 'b = box {x = "t"}\n'}, (("A",), ("B",)), "", "[NoBindingForBuiltin]", ("", "[NoBindingForBuiltin]"), borrowed=("B",)),
    Case("a shared module that does it, after a module that helps it in one part", {"N": NAT, "Low": BORROWS, "A": "import N\nimport Low\n", "B": "import Low\n"}, (("A",), ("B",)),
         "", "[NoBindingForBuiltin]", ("", "[NoBindingForBuiltin]"), borrowed=("Low",)),
    Case("both parts help it, and it passes everywhere", {"N": NAT, "Low": BORROWS, "A": "import N\nimport Low\n", "B": "import N\nimport Low\n"}, (("A",), ("B",)), borrowed=("Low",)),
    Case("twin: the module imports the type itself", {"A": NAT, "B": "open import Agda.Builtin.Nat\n" + BORROWS}, (("A",), ("B",))),
)


def study(at: Path, modules: Mapping[str, str]) -> None:
    for path in ("cleap-agda.agda-lib", "clients/clients.agda-lib"):
        (at / path).parent.mkdir(parents=True, exist_ok=True)
        shutil.copy(AGDA / path, at / path)
    for d in ("clients/main", "test/refused"):
        (at / d).mkdir(parents=True)
    for name, text in modules.items():
        p = at / path_of(name)
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(f"{PRAGMA}module {name} where\n{text}", encoding="utf-8")


def path_of(module: str) -> str:
    return f"src/{module.replace('.', '/')}.agda"


def collected(t: Tools, at: Path, scratch: Path, modules: Sequence[str]) -> tuple[str, Evidence | None]:
    """Agda's error, or the evidence."""
    if not modules:
        return "", None
    roots = [path_of(m) for m in modules]
    r = subprocess.run([t.collect, t.agda, t.reader, str(at), str(scratch), *roots], env=os.environ | {"LANG": "C.UTF-8"}, stdin=subprocess.DEVNULL, capture_output=True, text=True)
    if r.returncode:
        found = re.search(r"error: (\[\w+\])", r.stderr)
        return found.group(1) if found else r.stderr.strip()[-300:], None
    return "", gate.read_evidence(0, r.stdout, r.stderr, roots)


def said(e: Evidence, m: str) -> tuple[object, ...]:
    return e.projects.get(m), m in e.builtins, m in e.libraries, e.imports[m], frozenset(b for x, b in e.breaches if x == m)


def combined(parts: Sequence[Evidence]) -> dict[str, tuple[object, ...]]:
    out: dict[str, tuple[object, ...]] = {}
    for e in parts:
        for m in e.imports:
            if out.setdefault(m, said(e, m)) != said(e, m):
                raise NoVerdict(f"the parts disagree about {m}")
    return out


def attempt(t: Tools, c: Case, d: Path) -> tuple[bool, str]:
    at = d / "study"
    study(at, c.modules)
    one, two = c.parts
    joint, e = collected(t, at, d / "joint", [*one, *two])
    turned, f = collected(t, at, d / "turned", [*two, *one])
    apart = [collected(t, at, d / f"part{n}", p) for n, p in enumerate(c.parts)]
    ok = (joint, turned, tuple(a for a, _ in apart)) == (c.joint, c.turned, c.apart)
    notes = []
    if e is not None and f is not None:
        ok &= combined([e]) == combined([f])
        notes.append("the order changes nothing that the evidence says" if combined([e]) == combined([f]) else "THE ORDERS DIFFER")
    if e is not None and not any(a for a, _ in apart):
        same = combined([x for _, x in apart if x is not None]) == combined([e])
        ok &= same
        notes.append("the parts say the same as all together" if same else "THE PARTS SAY SOMETHING ELSE")
    if not any(a for a, _ in apart):
        last, fresh = last_import(t, d / "last", at, [interfaces(d / f"part{n}/study") for n, p in enumerate(c.parts) if p], [path_of(m) for p in c.parts for m in p])
        ok &= last == c.last and fresh == (TOP,)
        notes.append(f"one import over the parts' interfaces: {last or 'passes'}")
    if e is not None:
        found = borrowed(t, d / "joint/study")
        ok &= tuple(found) == c.borrowed
        notes += [f"{m} uses {', '.join(sorted(ms))} and doesn't import it" for m, ms in found.items()]
    text = f"{'ok    ' if ok else 'FAILED'}  {c.name}\n          together {joint or 'passes'}, turned {turned or 'passes'}, apart {' and '.join(a or 'passes' for a, _ in apart)}"
    return ok, text + "".join(f"\n          {n}" for n in notes) + "\n"


def stale(t: Tools, d: Path) -> list[tuple[bool, str]]:
    """The last import, when an interface isn't what the parts made. Agda says that it checks a module, and that is refused."""
    at = d / "study"
    study(at, {"Low": NAT, "A": "open import Low\na = n\n", "B": "open import Low\nb = n\n"})
    for n, m in enumerate("AB"):
        assert collected(t, at, d / f"part{n}", [m])[0] == ""
    made = [interfaces(d / f"part{n}/study") for n in (0, 1)]
    low = next(p for p in made[0] if p.endswith("/Low.agdai"))
    whole = made[0][low].read_bytes()
    changed = d / "changed"
    study(changed, {"Low": NAT.replace("n = 1", "n = 2"), "A": "open import Low\na = n\n", "B": "open import Low\nb = n\n"})
    cut = d / "cut.agdai"
    cut.write_bytes(whole[:len(whole) // 2])
    out: list[tuple[bool, str]] = []
    for name, sources, parts, again in (
            ("nothing is wrong", at, made, ()),
            ("a source has changed since", changed, made, ("Low", "A", "B")),
            ("an interface is missing", at, [{p: f for p, f in m.items() if p != low} for m in made], ("Low",)),
            ("an interface is cut", at, [{p: cut if p == low else f for p, f in m.items()} for m in made], ("Low",))):
        got = last_import(t, d / f"last-{len(out)}" / "study", sources, parts, [path_of("A"), path_of("B")])
        ok = got[0] == "" and set(got[1]) == {TOP, *again}
        out.append((ok, f"{'ok    ' if ok else 'FAILED'}  last import, {name}: Agda checks {' '.join(sorted(set(got[1]) - {TOP})) or 'nothing'} again\n" + ("" if ok else f"          {got}\n")))
    return out


def last_import(t: Tools, at: Path, sources: Path, parts: Sequence[Mapping[str, Path]], roots: Sequence[str]) -> tuple[str, tuple[str, ...]]:
    shutil.copytree(sources, at)            # its parent too, if need be
    for part in parts:
        for p, file in part.items():
            if not p.endswith(f"/{TOP}.agdai"):
                (at / p).parent.mkdir(parents=True, exist_ok=True)
                shutil.copy(file, at / p)
    return imported(t, at, at.with_name("home"), roots, at.with_name("log"))


def imported(t: Tools, agda: Path, home: Path, roots: Sequence[str], log: Path) -> tuple[str, tuple[str, ...]]:
    """Agda's error if there is one, and the modules that it checked instead of loading them."""
    home.mkdir(exist_ok=True)
    code, text = over(t, agda, home, roots, log), log.read_text(encoding="utf-8")
    found = re.search(r"error: (\[\w+\])", text)
    return ("" if code == 0 else found.group(1) if found else text[-300:]), tuple(re.findall(r"^\s*Checking (\S+)", text, re.M))


def cases() -> int:
    t = tools()
    with tempfile.TemporaryDirectory(prefix="caf9b-") as d, ThreadPoolExecutor(os.cpu_count() or 1) as pool:
        dirs = [Path(d) / str(n) for n in range(len(CASES))]
        for at in dirs:
            at.mkdir()
        good = 0
        for ok, text in pool.map(lambda x: attempt(t, *x), zip(CASES, dirs)):
            good += ok
            print(text, end="", flush=True)
        (Path(d) / "stale").mkdir()
        more = stale(t, Path(d) / "stale")
        print(*(text for _, text in more), sep="", end="")
    good, total = good + sum(ok for ok, _ in more), len(CASES) + len(more)
    print(f"{good} of {total} as expected")
    return 0 if good == total else 1


# What a module uses, against what it imports.

def interfaces(at: Path) -> dict[str, Path]:
    """Agda's interfaces below a copy of the study, by their path in it."""
    return {p.relative_to(at).as_posix(): p for p in at.rglob("*.agdai")}


def borrowed(t: Tools, at: Path) -> dict[str, set[str]]:
    """For each module: the modules whose names its definitions mention and which it doesn't reach by its imports."""
    prim = t.prim
    files = [*map(str, interfaces(at).values()), *map(str, prim.rglob("*.agdai"))]
    out = subprocess.run([t.mentions, *(str(at / s) for s in ("src", "clients", "clients/main", "test/refused")), str(prim)], input="".join(f + "\n" for f in files),
                         env=os.environ | {"LANG": "C.UTF-8"}, capture_output=True, text=True, check=True).stdout.splitlines()
    assert out[-1] == f"end\t{len(files)}", out[-1]
    imports: dict[str, set[str]] = {}
    mentions: dict[str, set[str]] = {}
    for line in out[:-1]:
        m, what, other = line.split("\t")
        (imports if what == "import" else mentions).setdefault(m, set()).add(other)

    def reach(m: str) -> set[str]:
        seen: set[str] = set()
        todo = [m]
        while todo:
            x = todo.pop()
            if x not in seen:
                seen.add(x)
                todo += imports.get(x, ())
        return seen
    found = {m: ms - reach(m) - ALWAYS for m, ms in sorted(mentions.items())}
    return {m: ms for m, ms in found.items() if ms}


# The whole study.

@dataclass(frozen=True)
class Built:
    """One check of some roots. What it was made from is written beside it, so that it isn't taken for another one's."""
    source: str                 # git's names for the study's sources
    roots: tuple[str, ...]      # in the order of their import
    code: int
    seconds: int

    def text(self) -> str:
        return json.dumps(asdict(self)) + "\n"


def build(t: Tools, at: Path, roots: Sequence[str]) -> Built:
    """Agda's own check of these roots through one module, as the collector does it, on a copy that keeps its interfaces. One that
    is there already is used if it has the same sources and roots and passed."""
    done, source = at / "built.json", " ".join(git("rev-parse", *(f"HEAD:agda/{p}" for p in ("src", "clients", "test", "cleap-agda.agda-lib"))).split())
    if done.exists():
        old = json.loads(done.read_text(encoding="utf-8"))
        found = Built(old["source"], tuple(old["roots"]), old["code"], old["seconds"])
        if (found.source, found.roots, found.code) == (source, tuple(roots), 0):
            return found
    shutil.rmtree(at, ignore_errors=True)
    (at / "home").mkdir(parents=True)
    unpack(at)
    start = time.monotonic()
    code = over(t, at / "agda", at / "home", roots, at / "log")
    built = Built(source, tuple(roots), code, round(time.monotonic() - start))
    done.write_text(built.text(), encoding="utf-8")
    return built


def git(*args: str) -> str:
    return subprocess.run(["git", *args], cwd=AGDA.parent, capture_output=True, text=True, check=True).stdout


def unpack(at: Path) -> None:
    packed = subprocess.run(["git", "archive", "HEAD", "agda"], cwd=AGDA.parent, capture_output=True, check=True).stdout
    subprocess.run(["tar", "x", "-C", str(at)], input=packed, check=True)


def over(t: Tools, agda: Path, home: Path, roots: Sequence[str], log: Path) -> int:
    """A module that imports all the roots, and Agda on it."""
    names = [r.split("/", 1)[1].removesuffix(".agda").replace("/", ".") for r in roots]
    (agda / f"src/{TOP}.agda").write_text(f"{PRAGMA}module {TOP} where\n" + "".join(f"import {n}\n" for n in names), encoding="utf-8")
    with log.open("w") as f:
        return subprocess.run([t.agda, "--trace-imports=3", f"src/{TOP}.agda"], cwd=agda, env={"HOME": str(home), "LANG": "C.UTF-8", "PATH": os.environ["PATH"]}, stdout=f, stderr=f).returncode


def whole(at: Path, shares: Sequence[Sequence[str]]) -> int:
    t = tools()
    roots = sorted(r for s in shares for r in s)
    runs = [("joint", roots), *((f"share{n}", s) for n, s in enumerate(shares, 1))]
    with ThreadPoolExecutor(len(runs)) as pool:
        builds = list(pool.map(lambda r: build(t, at / r[0], r[1]), runs))
    for (name, _), b in zip(runs, builds):
        print(f"{name}: {len(b.roots)} roots, exit {b.code} after {b.seconds} s", flush=True)
    if any(b.code for b in builds):
        print("no comparison: a run failed")       # what it left may still fit, and would say nothing
        return 1
    joint, one, two = (interfaces(at / n / "agda") for n in ("joint", "share1", "share2"))
    for files in (joint, one, two):
        for p in [p for p in files if p.endswith(f"/{TOP}.agdai")]:
            del files[p]
    both = one.keys() & two.keys()
    unequal = sorted(p for p in both if one[p].read_bytes() != two[p].read_bytes())
    parts = {**one, **two}
    other = sorted(p for p in joint.keys() & parts.keys() if joint[p].read_bytes() != parts[p].read_bytes())
    print(f"interfaces: {len(joint)} together; apart {len(one)} and {len(two)}, {len(both)} of them in both")
    print(f"in one way only: {len(joint.keys() ^ parts.keys())}; the parts' own differ in {len(unequal)}, and differ from those of all together in {len(other)}", *other[:5])
    lone = borrowed(t, at / "joint/agda")
    print(f"modules that use what they don't import: {len(lone)}", *(f"{m}: {', '.join(sorted(ms))}" for m, ms in lone.items()), sep="\n  ")
    last = final(t, at, roots, parts)
    return 0 if not (joint.keys() ^ parts.keys() or unequal or other or lone) and last else 1


def final(t: Tools, at: Path, roots: Sequence[str], parts: Mapping[str, Path]) -> bool:
    """One import of all the roots over the interfaces that the parts made. Agda must load every one and check only the module on top."""
    d = at / "final"
    shutil.rmtree(d, ignore_errors=True)
    (d / "home").mkdir(parents=True)
    unpack(d)
    start = time.monotonic()
    for p, file in parts.items():
        (d / "agda" / p).parent.mkdir(parents=True, exist_ok=True)
        shutil.copy(file, d / "agda" / p)
    copied = time.monotonic()
    error, checked = imported(t, d / "agda", d / "home", roots, d / "log")
    took = time.monotonic() - copied
    size = sum(f.stat().st_size for f in parts.values())
    print(f"last import: {error or "passes"}, {took:.1f} s after {copied - start:.1f} s for copying {len(parts)} interfaces of {size / 1e6:.0f} MB; checked: {' '.join(checked)}")
    return not error and checked == (TOP,)


def main() -> int:
    ap = argparse.ArgumentParser(prog="trial.py")
    sub = ap.add_subparsers(dest="command", required=True)
    sub.add_parser("cases")
    w = sub.add_parser("whole")
    w.add_argument("directory", type=Path)
    w.add_argument("roots", type=Path, nargs=2)
    a = ap.parse_args()
    return cases() if a.command == "cases" else whole(a.directory.resolve(), [p.read_text().split() for p in a.roots])


if __name__ == "__main__":
    sys.exit(main())
