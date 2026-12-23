#!/usr/bin/env python3
"""The 4.37.1 candidate of step I17B: a copy of the tree, on the other toolchain, and its axiom pins.

    candidate.py make TREE PINS       turn TREE (an exported copy, never a checkout) into the candidate
    candidate.py pins PINS ROOTS ...  judge the pins by the axioms in ROOTS, files which `verify` wrote
    candidate.py copies SCOPE_LEAN AUDIT_MAIN    the definitions copied from the audit are still the audit's
    candidate.py select NAMES SCOPE   the lines of SCOPE with the names of NAMES; each must be there
    candidate.py seal HERE REPO OUT MODE FAILED  write OUT/evidence.json
    candidate.py check HERE REPO EVIDENCE        refuse evidence made from anything but the present inputs
    candidate.py --self-test

`make` does three things, and `run.sh` nothing else to the sources:

1. it takes the guard off every pin of the form `#guard_msgs in #print axioms x`, and records the pin (its
   name and axioms) in PINS. Nothing is lost by that: `pins` checks every one, and the build still prints
   what the stock declaration uses;
2. it applies `candidate.patch`: the port's edits, and the guards whose message differs on the stock build;
3. it writes the toolchain.

`pins` holds the rebuilt axioms of a theorem against its pin, and the *stock* axioms of anything else: a
computation is never cleared by a proof about it.

The evidence names what it was made from by hash: the revision and its tree, the toolchain's programs, and every
file of this package, which are the interface, the translator, the judge, the policy and the port. If one of them
changes, `check` refuses the evidence, and only a new run gives another.
"""

from __future__ import annotations

import hashlib
import json
import re
import shutil
import subprocess
import sys
import tempfile
from collections import Counter
from dataclasses import dataclass
from pathlib import Path
from typing import Final

TOOLCHAIN: Final = "leanprover/lean4:v4.37.1\n"
PIN: Final = re.compile(
    r"/--(?P<doc>(?:(?!-/).)*?)-/(?P<gap>\s*)#guard_msgs(?:(?:[^\n]|\n(?=\s*in\b))*?)\bin\s+(?P<cmd>#print axioms)", re.S)
MESSAGE: Final = re.compile(
    r"'(?P<name>[^\n]+?)' (?:depends on axioms: \[(?P<axioms>[^\]]*)\]|does not depend on any axioms)")


class CandidateError(Exception):
    """The tree or a file isn't as expected."""


@dataclass(frozen=True)
class Pin:
    file: str
    name: str
    axioms: frozenset[str]

    def line(self) -> str:
        return f"{self.file}\t{self.name}\t{' '.join(sorted(self.axioms))}"


def unpin(file: str, text: str) -> tuple[str, list[Pin]]:
    """The text without its axiom guards, and the pins they held."""
    pins: list[Pin] = []

    def take(m: re.Match[str]) -> str:
        found = list(MESSAGE.finditer(m["doc"]))
        if len(found) != 1:
            raise CandidateError(f"{file}: an axiom guard with {len(found)} messages: {m['doc'].strip()[:80]}")
        axioms = frozenset(a.strip() for a in (found[0]["axioms"] or "").split(",") if a.strip())
        pins.append(Pin(file, found[0]["name"], axioms))
        return f"/-{m['doc']}-/{m['gap']}{m['cmd']}"

    return PIN.sub(take, text), pins


def make(tree: Path, out: Path, patch: Path) -> None:
    if (tree / ".git").exists():
        raise CandidateError(f"{tree} is a checkout; give an exported copy")
    pins: list[Pin] = []
    for path in sorted(tree.rglob("*.lean")):
        name = path.relative_to(tree)
        if ".lake" in name.parts or "conservativity" in name.parts:
            continue
        text = path.read_text(encoding="utf-8")
        new, found = unpin(str(name), text)
        pins += found
        if new != text:
            path.write_text(new, encoding="utf-8")
    subprocess.run(["patch", "-p1", "--fuzz=0", "--quiet", "-d", str(tree), "-i", str(patch.resolve())], check=True)
    (tree / "lean-toolchain").write_text(TOOLCHAIN, encoding="utf-8")
    out.write_text("".join(p.line() + "\n" for p in pins), encoding="utf-8")
    print(f"{len(pins)} axiom pins recorded")


def read_pins(path: Path) -> list[Pin]:
    rows = [line.split("\t") for line in path.read_text(encoding="utf-8").splitlines()]
    return [Pin(f, n, frozenset(a.split())) for f, n, a in rows]


Row = tuple[str, frozenset[str], frozenset[str]]


def judge(pins: list[Pin], roots: dict[tuple[str, str], Row]) -> tuple[list[str], int, int]:
    """What is wrong, and the numbers of theorems and of other constants judged. A row is found by the module of
    the pin and the name, or else by the name alone, under the module ""."""
    wrong: list[str] = []
    theorems = others = 0
    for p in pins:
        module = p.file.removesuffix(".lean").replace("/", ".")
        row = roots.get((module, p.name)) or roots.get(("", p.name))
        if row is None:
            wrong.append(f"{p.file}: {p.name}: not among the roots")
            continue
        kinds, stock, rebuilt = row
        theorem = "T" in kinds
        theorems, others = theorems + theorem, others + (not theorem)
        got = rebuilt if theorem else stock
        if got != p.axioms:
            which = "rebuilt" if theorem else "stock"
            wrong.append(f"{p.file}: {p.name}: pinned [{', '.join(sorted(p.axioms))}], {which} [{', '.join(sorted(got))}]")
    return wrong, theorems, others


def pins_command(pins: Path, roots: list[Path]) -> int:
    table: dict[tuple[str, str], Row] = {}
    for file in roots:
        for line in file.read_text(encoding="utf-8").splitlines():
            name, module, kinds, stock, rebuilt, *_ = line.split("\t")
            row = (kinds, frozenset(stock.split()), frozenset(rebuilt.split()))
            table[module, name] = row
            table.setdefault(("", name), row)
    wrong, theorems, others = judge(read_pins(pins), table)
    for w in wrong:
        print(w)
    print(f"pins: {theorems} theorems judged by their rebuilt proofs, {others} other constants by the stock build; "
          f"{len(wrong)} differ")
    return 1 if wrong else 0


COPIED: Final = (("defaultProfileRoots", "profileRoots"), ("defaultExcluded", "excludedRoots"), ("isAudited", "isAudited"))


def body_of(text: str, name: str) -> str:
    """The text of a `def` after its `:=`, up to the next empty line or declaration, with single spaces."""
    m = re.search(rf"^def {name}\b[^\n]*(?:\n[ \t][^\n]*)*", text, re.M)
    if m is None or ":=" not in m[0]:
        raise CandidateError(f"no definition of {name}")
    return " ".join(m[0].split(":=", 1)[1].split())


def copies(scope: str, audit: str) -> list[str]:
    """The copied definitions that differ."""
    return [ours for theirs, ours in COPIED if body_of(audit, theirs) != body_of(scope, ours)]


def select(names: list[str], scope: list[str]) -> list[str]:
    """The lines of a scope with the names that begin `names`, in that order."""
    rows = {line.split("\t")[0]: line for line in scope}
    lost = [n for n in (line.split("\t")[0] for line in names) if n not in rows]
    if lost:
        raise CandidateError(f"not in the scope: {', '.join(lost)}")
    return [rows[line.split("\t")[0]] for line in names]


def digest(path: Path) -> str:
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def package_files(here: Path) -> list[Path]:
    """The files of this package that a verdict depends on."""
    kinds = {".lean", ".py", ".sh", ".patch", ".toml", ".tsv", ".txt"}
    named = {"lean-toolchain"}
    return [p for p in sorted(here.rglob("*")) if p.is_file() and (p.suffix in kinds or p.name in named)
            and not {".lake", "out"} & set(p.relative_to(here).parts)]


def inputs(here: Path, repo: Path) -> dict[str, str]:
    """What a verdict is made from, by hash."""
    revision = (here / "revision").read_text(encoding="utf-8").strip()
    tree = subprocess.run(["git", "-C", str(repo), "rev-parse", f"{revision}^{{tree}}"], check=True, capture_output=True,
                          text=True).stdout.strip()
    return {"revision": revision, "tree": tree,
            **{str(p.relative_to(here)): digest(p) for p in package_files(here)}}


def toolchain() -> dict[str, str]:
    """The programs that did the work: the `lean` in PATH and its libraries."""
    if shutil.which("lean") is None:
        raise CandidateError("no lean in PATH")
    run = subprocess.run(["lean", "--print-prefix"], check=True, capture_output=True, text=True)
    prefix = Path(run.stdout.strip())
    version = subprocess.run(["lean", "--version"], check=True, capture_output=True, text=True).stdout.strip()
    files = [prefix / "bin/lean", *sorted((prefix / "lib/lean").glob("*.so"))]
    return {"version": version, **{str(p.relative_to(prefix)): digest(p) for p in files if p.exists()}}


def totals(verdict: Path) -> dict[str, dict[str, int]]:
    """Counts by kind of root."""
    out: dict[str, Counter[str]] = {}
    for line in verdict.read_text(encoding="utf-8").splitlines():
        _name, _module, kinds, stock, rebuilt, _budget, source, statement = line.split("\t")
        c = out.setdefault(kinds, Counter())
        c["roots"] += 1
        c[f"budget {source}"] += 1
        c["stock needs Classical.choice"] += "Classical.choice" in stock.split()
        c["rebuilt needs Classical.choice"] += "Classical.choice" in rebuilt.split()
        c["statement interpreted"] += statement == "interpreted"
    return {k: dict(sorted(v.items())) for k, v in sorted(out.items())}


def seal(here: Path, repo: Path, out: Path, mode: str, failed: str) -> None:
    results = ["stock/scope.tsv", "stock/graph.tsv", "stock/modules.txt", "baseline/scope.tsv", "certificate.olean",
               "failures.tsv", "verdict.tsv", "pins.tsv", "relevance.tsv", "stock-audit.log"]
    evidence = {"mode": mode, "passed": failed == "0", "inputs": inputs(here, repo), "toolchain": toolchain(),
                "results": {r: digest(out / r) for r in results if (out / r).exists()},
                "totals": totals(out / "verdict.tsv")}
    (out / "evidence.json").write_text(json.dumps(evidence, indent=1) + "\n", encoding="utf-8")


def stale(evidence: dict[str, str], now: dict[str, str]) -> list[str]:
    """The inputs that differ from those the evidence was made from."""
    return sorted(k for k in evidence.keys() | now.keys() if evidence.get(k) != now.get(k))


def check(here: Path, repo: Path, path: Path) -> int:
    evidence = json.loads(path.read_text(encoding="utf-8"))
    changed = stale(evidence["inputs"], inputs(here, repo))
    for c in changed:
        print(f"stale: {c} isn't what the evidence was made from")
    if evidence["mode"] != "full":
        print("the evidence is of the example alone")
    if not evidence["passed"]:
        print("the run did not pass")
    return 1 if changed or evidence["mode"] != "full" or not evidence["passed"] else 0


def self_test() -> int:
    text = ("/-- info: 'A.x' depends on axioms: [propext, Quot.sound] -/\n#guard_msgs in #print axioms x\n"
            "/--\ninfo: 'A.y' does not depend on any axioms\n-/\n#guard_msgs in\n#print axioms y\n"
            "/-- info: 3 -/\n#guard_msgs in #eval 3\n")
    new, pins = unpin("A.lean", text)
    both = frozenset({"propext", "Quot.sound"})
    assert [(p.name, p.axioms) for p in pins] == [("A.x", both), ("A.y", frozenset())]
    assert new.count("#guard_msgs") == 1 and new.count("#print axioms") == 2 and new.count("/--") == 1
    stock = both | {"Classical.choice"}
    assert judge(pins, {("", "A.x"): ("Tt", stock, both), ("A", "A.y"): ("Dc", frozenset(), frozenset())}) == ([], 1, 1)
    # A proof that still uses choice, a computation cleared only by its rebuilt form, a root that isn't there.
    assert len(judge(pins, {("", "A.x"): ("Tt", stock, stock), ("", "A.y"): ("Dc", stock, frozenset())})[0]) == 2
    assert len(judge(pins, {})[0]) == 2
    try:
        unpin("B.lean", "/-- info: nothing -/\n#guard_msgs in #print axioms z\n")
    except CandidateError:
        pass
    else:
        raise AssertionError("a guard without a message was accepted")
    with tempfile.TemporaryDirectory() as tmp:
        pin_file = Path(tmp) / "pins.tsv"
        pin_file.write_text("".join(p.line() + "\n" for p in pins), encoding="utf-8")
        assert read_pins(pin_file) == pins
    audit = "def defaultProfileRoots : List Name := [`A]\n\ndef defaultExcluded : List Name := [`B]\n" \
        "def isAudited (r : List Name) (m : Name) : Bool :=\n  r.any f\n"
    ours = "def profileRoots : List Name := [`A]\ndef excludedRoots : List Name := [`B]\n" \
        "def isAudited (r : List Name) (m : Name) : Bool := r.any f\n"
    assert copies(ours, audit) == [] and copies(ours.replace("[`B]", "[]"), audit) == ["excludedRoots"]
    assert select(["b\tM", "a"], ["a\t1", "b\t2", "c\t3"]) == ["b\t2", "a\t1"]
    try:
        select(["d"], ["a\t1"])
    except CandidateError:
        pass
    else:
        raise AssertionError("a lost name was accepted")
    made = {"revision": "1", "Conservativity/Interface.lean": "x", "lean-toolchain": "y"}
    assert stale(made, dict(made)) == []
    for k in made:
        assert stale(made, {**made, k: "other"}) == [k]
    assert stale(made, {**made, "new.lean": "z"}) == ["new.lean"]
    assert stale({k: v for k, v in made.items() if k != "revision"}, made) == ["revision"]
    print("candidate: self-test passed")
    return 0


def main(argv: list[str]) -> int:
    match argv:
        case ["--self-test"]:
            return self_test()
        case ["make", tree, pins]:
            make(Path(tree), Path(pins), Path(__file__).with_name("candidate.patch"))
            return 0
        case ["pins", pins, *roots] if roots:
            return pins_command(Path(pins), [Path(r) for r in roots])
        case ["copies", scope, audit]:
            differ = copies(Path(scope).read_text(encoding="utf-8"), Path(audit).read_text(encoding="utf-8"))
            if differ:
                raise CandidateError(f"not the audit's definition any more: {', '.join(differ)}")
            return 0
        case ["select", names, scope]:
            print("\n".join(select(Path(names).read_text(encoding="utf-8").splitlines(),
                                   Path(scope).read_text(encoding="utf-8").splitlines())))
            return 0
        case ["seal", here, repo, out, mode, failed]:
            seal(Path(here), Path(repo), Path(out), mode, failed)
            return 0
        case ["check", here, repo, evidence]:
            return check(Path(here), Path(repo), Path(evidence))
        case _:
            print(__doc__, file=sys.stderr)
            return 2


if __name__ == "__main__":
    try:
        sys.exit(main(sys.argv[1:]))
    except (CandidateError, subprocess.CalledProcessError) as e:
        sys.exit(f"candidate: {e}")
