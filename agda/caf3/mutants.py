#!/usr/bin/env python3
"""Part `roots` of the check on changed copies of the study (step CAF3). Nothing in the checkout changes.

Each copy is a git repository of its own: its first commit holds a part of the study, taken
from the real one, and its second commit one change. The job's own command runs there, `agda/scripts/check.sh roots`, with
the first commit as the base. Expected are the exit code and *all* the findings, each by a part of its text.

Usage: mutants.py [--jobs N] [NAME...]      needs Nix. Names: those that it prints; none means all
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
from collections.abc import Callable, Mapping, Sequence
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path
from typing import Final

sys.dont_write_bytecode = True
import gate

AGDA: Final = Path(__file__).resolve().parent.parent
REPO: Final = AGDA.parent
CORE: Final = gate.AUDITED_OPTIONS
CANONICAL: Final = "clients/CA9A/Canonical.agda"
BAG: Final = "src/Kics/Bag.agda"
PROGRAMS: Final = ("clients/CA10F/Program.agda", "clients/CA10J/Program.agda")
LABELS: Final = "clients/CA9A/Labels.agda"
CHOICE: Final = "src/Interface/Choice.agda"     # which only Labels reaches
SMALL: Final = (CANONICAL, LABELS)


@dataclass(frozen=True)
class Copy:
    """A copy of the study, as a mutant changes it."""
    agda: Path

    def text(self, path: str, change: Callable[[str], str]) -> None:
        old = (self.agda / path).read_text()
        new = change(old)
        assert new != old, f"nothing to change in {path}"
        (self.agda / path).write_text(new)

    def add(self, path: str, text: str) -> None:
        assert not (self.agda / path).exists(), path
        (self.agda / path).parent.mkdir(parents=True, exist_ok=True)
        (self.agda / path).write_text(text)

    def drop(self, path: str) -> None:
        (self.agda / path).unlink()

    def line(self, path: str, new: str | None) -> None:
        """Replaces the inventory's line for a path."""
        self.text("caf3/inventory/study.tsv", lambda t: "".join(
            "" if l.split("\t")[1:2] == [path] and new is None else f"{new}\n" if l.split("\t")[1:2] == [path] else l for l in t.splitlines(True)))

    def admit(self, *lines: tuple[str, ...]) -> None:
        self.add("caf3/inventory/NEW.tsv", "".join("\t".join(l) + "\n" for l in lines))

    def explain(self, *cells: str) -> None:
        self.add("caf3/changes/NEW.tsv", "\t".join(cells) + "\n")


@dataclass(frozen=True)
class Mutant:
    name: str
    change: Callable[[Copy], None]
    code: int
    findings: tuple[str, ...] = ()      # for every finding, in any order, a part of it
    unknown: tuple[str, ...] = ()       # and for everything without a verdict
    roots: tuple[str, ...] = SMALL


def module(name: str, *imports: str, header: str = "{-# OPTIONS --safe --cubical-compatible #-}") -> str:
    return "\n".join([header, f"module {name} where", *(f"import {i}" for i in imports)]) + "\n"


# The changes that need more than one step. The new modules lie in clients/CA99.

def core(name: str) -> tuple[str, ...]:
    return ("core", f"clients/CA99/{name}.agda", CORE)


def root(name: str) -> tuple[str, ...]:
    return ("core-root", f"clients/CA99/{name}.agda", CORE)


def support(name: str, kind: str = "support-root") -> tuple[str, ...]:
    return (kind, f"clients/CA99/{name}.agda", CORE, "a test")


def adding(modules: Mapping[str, Sequence[str] | str], *lines: tuple[str, ...]) -> Callable[[Copy], None]:
    """New modules, each with its imports or its whole text, and their lines."""
    def change(c: Copy) -> None:
        for name, content in modules.items():
            c.add(f"clients/CA99/{name}.agda", content if isinstance(content, str) else module(f"CA99.{name}", *content))
        if lines:
            c.admit(*lines)
    return change


def dropped(c: Copy) -> None:
    c.drop(LABELS)
    c.line(LABELS, None)


def retired(c: Copy) -> None:
    dropped(c)
    c.line(CHOICE, f"core-root\t{CHOICE}\t{CORE}")
    c.explain(LABELS, f"core-root | {CORE}", "absent", "no longer needed")


def demoted(c: Copy) -> None:
    c.line(LABELS, f"support-root\t{LABELS}\t{CORE}\tit only prints")


def demoted_openly(c: Copy) -> None:
    demoted(c)
    c.explain(LABELS, f"core-root | {CORE}", f"support-root | {CORE}", "it only prints")


def override(c: Copy) -> None:
    c.text(BAG, lambda t: t.replace("--cubical-compatible #-}", "--cubical-compatible\n             -WnoUnsupportedIndexedMatch\n  #-}", 1))


def override_admitted(c: Copy) -> None:
    override(c)
    new = f"{CORE} -WnoUnsupportedIndexedMatch"
    c.line(BAG, f"core\t{BAG}\t{new}")
    c.explain(BAG, f"core | {CORE}", f"core | {new}", "a warning is in the way")


def lenient(path: str) -> Callable[[Copy], None]:
    """A library file that no longer makes warnings errors, with its line and a reason."""
    def change(c: Copy) -> None:
        old = gate.settings_of((c.agda / path).read_text())
        c.text(path, lambda t: t.replace("-W error", "-W warn"))
        new = gate.settings_of((c.agda / path).read_text())
        c.line(path, f"library\t{path}\t{new}")
        c.explain(path, f"library | {old}", f"library | {new}", "warnings are in the way")
    return change


def ambiguous(c: Copy) -> None:
    c.add("clients/Kics/Bag.agda", module("Kics.Bag"))
    c.admit(("core-root", "clients/Kics/Bag.agda", CORE))


def programs_as_core(c: Copy) -> None:
    for p in PROGRAMS:
        c.line(p, f"core-root\t{p}\t{CORE}")


def collector(body: str) -> Callable[[Copy], None]:
    """Another end of the collector of evidence, in place of `exec nix-shell ...`."""
    return lambda c: c.text("caf3/audit.sh", lambda t: re.sub(r"^  exec nix-shell .*$", lambda _: "  " + body, t, count=1, flags=re.M))


def interface_lost(c: Copy) -> None:
    """The interface of Kics.Bag is gone when the reader looks for it."""
    line = "        text <- readFile dot\n"
    c.text("caf3/src/Collect.hs", lambda t: t.replace(line, line + '        removeFile (copy </> "_build" </> version </> "agda/src/Kics/Bag.agdai")\n', 1))


ACCUMULATOR: Final = """{-# OPTIONS --safe --cubical-compatible #-}
module CA99.Sum where
open import Kics.Base
open import Agda.Builtin.Strict using (primForce)

sum : List Nat → Nat → Nat
sum []       n = n
sum (m ∷ ms) n = primForce (n + m) (sum ms)

_ : sum (1 ∷ 2 ∷ 3 ∷ []) 0 ≡ 6
_ = refl
"""

S: Final = "Agda.Builtin.Strict"
FORCES: Final = module("CA99.Force", "Agda.Primitive") + """open Agda.Primitive
primitive
  primForce : ∀ {a b} {A : Set a} {B : A → Set b} (x : A) → (∀ x → B x) → B x
"""
# The same where a search of the text has to know Agda's rules: private, in a module of its own, two in one block, and on one line.
HIDDEN: Final = module("CA99.Hidden", "Agda.Primitive", "Agda.Builtin.Equality") + """open Agda.Primitive
open Agda.Builtin.Equality
private
  module Inner where
    primitive primForce : ∀ {a b} {A : Set a} {B : A → Set b} (x : A) → (∀ x → B x) → B x
              primForceLemma : ∀ {a b} {A : Set a} {B : A → Set b} (x : A) (f : ∀ x → B x) → primForce x f ≡ f x
"""
SPOKEN: Final = module("CA99.Spoken", "Agda.Builtin.String") + """open Agda.Builtin.String
-- primitive primForce : a comment, and so is what follows
{- primitive
     primForce : {A : Set} → A → A
   {-# BUILTIN FROMNAT number #-} -}
spoken : String
spoken = "primitive primForce {-# BUILTIN FROMNAT number #-}"
"""
NUMBER: Final = module("CA99.First", "Agda.Builtin.Nat") + "open Agda.Builtin.Nat\nn : Nat\nn = 1\n"
BORROWS: Final = module("CA99.Second", "Agda.Primitive") + "data Box {A : Set} (x : A) : Set where\n  box : Box x\nb = box {x = 3}\n"
# Agda drops a private definition that nothing uses. What it borrows is seen by the tokens alone.
DROPPED: Final = BORROWS.replace("b = box {x = 3}\n", "private\n  b = box {x = 3}\n")
WITH: Final = module("CA99.Second", "Agda.Primitive") + """data One : Set where
  one : One
private
  f : One → One
  f x with x in e
  ... | one = one
"""
# Two kinds of literal that need no builtin.
LITERALS: Final = module("CA99.Second", "Agda.Primitive") + """data One : Set where
  one : One
infixl 6 _and_
_and_ : One → One → One
one and one = one
{-# WARNING_ON_USAGE _and_ "it has 1 value" #-}
"""
BINDS: Final = module("CA99.Literal", "Kics.Base") + """number : {A : Set} → A → A
number x = x
{-# BUILTIN FROMNAT number #-}
"""
WRITES: Final = "CA99.Second writes a number in line 6, and nothing that it imports binds the builtin NATURAL"
UNEXPLAINED: Final = "and no line that this change adds in caf3/changes/ says why"
WARNS: Final = "treats warnings otherwise"
BAG_OFF: Final = "Kics.Bag switches off the warning UnsupportedIndexedMatch_"


def boundary(*path: str) -> str:
    return f"[{' -> '.join(path)}]"


MUTANTS: Final[tuple[Mutant, ...]] = (
    Mutant("no change", lambda c: c.add("note.txt", "nothing\n"), 0),
    # The inventory.
    Mutant("a new module without a line", adding({"New": ["CA9A.Canonical"]}), 1, ("clients/CA99/New.agda is new and has no line",)),
    Mutant("twin: with its line in a new file", adding({"New": ["CA9A.Canonical"]}, root("New")), 0),
    Mutant("a root's line dropped", lambda c: c.line(LABELS, None), 1, (f"{LABELS} is new and has no line", f"to 'absent', {UNEXPLAINED}", f"{CHOICE} is core, and no root reaches it")),
    Mutant("a root dropped with its file", dropped, 1, (f"to 'absent', {UNEXPLAINED}", f"{CHOICE} is core, and no root reaches it")),
    Mutant("twin: dropped with its file, and a reason", retired, 0),
    Mutant("a root's file gone", lambda c: c.drop(LABELS), 2, (f"{LABELS} is in the inventory as core-root, and there is no such file",), (f"no such root: {LABELS}",)),
    Mutant("a root made a module that no root reaches", lambda c: c.line(LABELS, f"core\t{LABELS}\t{CORE}"), 1,
           (f"to 'core | {CORE}', {UNEXPLAINED}", f"{LABELS} is core, and no root reaches it", f"{CHOICE} is core, and no root reaches it")),
    Mutant("a root made support without a word", demoted, 1, (f"to 'support-root | {CORE}', {UNEXPLAINED}",)),
    Mutant("twin: made support openly", demoted_openly, 0),
    # Options.
    Mutant("a warning switched off over several lines", override, 1, (f"{BAG} has other options than its line", BAG_OFF)),
    Mutant("a warning switched off, with its line and a reason", override_admitted, 1, (f"{BAG}: an audited module has the options", BAG_OFF)),
    Mutant("twin: the right options over several lines", lambda c: c.text(BAG, lambda t: "-- A comment.\n" + t.replace(
        "{-# OPTIONS --safe --cubical-compatible #-}", "{-# OPTIONS\n      --safe\n      --cubical-compatible #-}", 1)), 0),
    Mutant("a header in a Cubical mode", lambda c: c.text(BAG, lambda t: t.replace("--cubical-compatible", "--cubical", 1)), 2,
           (f"{BAG} has other options than its line",), ("Agda doesn't accept the roots",)),
    Mutant("the study's library file made lenient", lambda c: c.text("cleap-agda.agda-lib", lambda t: t.replace("-W error", "-W warn")), 1,
           ("cleap-agda.agda-lib has other options than its line", f"Kics.Bag {WARNS}", f"Kics.Base {WARNS}", f"Interface.Choice {WARNS}")),
    Mutant("the library file made lenient, with its line and a reason", lenient("cleap-agda.agda-lib"), 1, (f"Kics.Bag {WARNS}", f"Kics.Base {WARNS}", f"Interface.Choice {WARNS}")),
    Mutant("the clients' library file made lenient, with its line and a reason", lenient("clients/clients.agda-lib"), 1, (f"CA9A.Canonical {WARNS}", f"CA9A.Labels {WARNS}")),
    Mutant("twin: a library file laid out otherwise", lambda c: c.text("cleap-agda.agda-lib", lambda t: "-- A comment.\n" + t.replace("flags: ", "flags:   ")), 0),
    # No evidence.
    Mutant("a module in two places", ambiguous, 2, (), ("Kics.Bag",)),
    Mutant("twin: a module of the same last name", adding({"Bag": ["Kics.Bag"]}, root("Bag")), 0),
    Mutant("an interface is missing", interface_lost, 2, (), ("ended with exit code 2",)),
    Mutant("the collector is killed", collector("kill -SEGV $$"), 2, (), ("ended with exit code -11",)),
    Mutant("the collector says nothing and ends with 0", collector("exit 0"), 2, (), ("the evidence isn't whole",)),
    Mutant("the collector's toolchain fails with 1", collector("echo 'error: cannot download' >&2; exit 1"), 2, (), ("ended with exit code 1: error: cannot download",)),
    Mutant("a base that isn't there", lambda c: c.add("no-base", ""), 2, (), ("git rev-parse",)),
    # The two classes.
    Mutant("core imports Strict", adding({"Proof": [S]}, root("Proof")), 1, (boundary("CA99.Proof", S),)),
    Mutant("core imports Strict through core", adding({"Between": [S], "Proof": ["CA99.Between"]}, core("Between"), root("Proof")), 1,
           (boundary("CA99.Proof", "CA99.Between", S),)),
    Mutant("the same core module, reached from support alone", adding({"Between": [S], "Print": ["CA99.Between"]}, core("Between"), support("Print")), 1,
           ("CA99.Between is core and imports " + S + ", which only executable support may use " + boundary("CA99.Print", "CA99.Between", S),)),
    Mutant("core imports harmless support", adding({"Help": ["Kics.Base"], "Proof": ["CA99.Help"]}, support("Help", "support"), root("Proof")), 1,
           ("CA99.Proof is core and imports CA99.Help, which is executable support",)),
    Mutant("twin: support imports core", adding({"Help": ["Kics.Base", "CA99.Proof"], "Proof": ["Kics.Base"]}, support("Help"), root("Proof")), 0),
    Mutant("support imports Agda.Builtin.IO", adding({"Print": [S, "Agda.Builtin.IO"]}, support("Print")), 1,
           ("CA99.Print is support and imports Agda.Builtin.IO " + boundary("CA99.Print", "Agda.Builtin.IO"),)),
    Mutant("twin: support forces a sum", adding({"Sum": ACCUMULATOR}, support("Sum")), 0),
    # What a module takes of Agda's own without an import.
    Mutant("core declares primForce itself", adding({"Force": FORCES}, root("Force")), 1, ("CA99.Force declares the primitive primForce itself " + boundary("CA99.Force"),)),
    Mutant("core reaches a module that declares it", adding({"Force": FORCES, "Proof": ["CA99.Force"]}, core("Force"), root("Proof")), 1,
           ("CA99.Force declares the primitive primForce itself " + boundary("CA99.Proof", "CA99.Force"),)),
    Mutant("core declares two primitives in a private module, and on the keyword's line", adding({"Hidden": HIDDEN}, root("Hidden")), 1,
           ("CA99.Hidden declares the primitive primForce itself", "CA99.Hidden declares the primitive primForceLemma itself")),
    Mutant("core binds a builtin in a pragma over three lines", adding({"Literal": BINDS.replace("{-# BUILTIN FROMNAT number #-}", "{-#\n  BUILTIN FROMNAT\n  number #-}")}, root("Literal")), 1,
           ("CA99.Literal binds the builtin FROMNAT itself",)),
    Mutant("twin: the words in comments and a string", adding({"Spoken": SPOKEN}, root("Spoken")), 0),
    # The roots are imported in the order of their paths: First helps Second, which is how Agda accepts it at all.
    Mutant("core writes a number without importing its type, after a module that does", adding({"First": NUMBER, "Second": BORROWS}, root("First"), root("Second")), 1,
           ("CA99.Second uses Agda.Builtin.Nat and doesn't import it " + boundary("CA99.Second"), WRITES + " " + boundary("CA99.Second"))),
    Mutant("the same in a private definition that nothing uses", adding({"First": NUMBER, "Second": DROPPED}, root("First"), root("Second")), 1, (WRITES.replace("line 6", "line 7"),)),
    Mutant("twin: there with the import", adding({"First": NUMBER, "Second": DROPPED.replace("Agda.Primitive", "Agda.Builtin.Nat")}, root("First"), root("Second")), 0),
    Mutant("core takes the equality for `with … in` from an earlier module, in a private definition", adding({"First": ["Agda.Builtin.Equality"], "Second": WITH}, root("First"), root("Second")), 1,
           ("CA99.Second writes `with … in` in line 8, and nothing that it imports binds the builtin EQUALITY",)),
    Mutant("twin: the number of a fixity and the text of a warning", adding({"Second": LITERALS}, root("Second")), 0),
    Mutant("a module below two roots does", adding({"First": NUMBER, "Second": BORROWS, "Third": ["CA99.First", "CA99.Second"], "Fourth": ["CA99.Second"]}, root("First"), core("Second"), root("Third"), root("Fourth")), 1,
           ("CA99.Second uses Agda.Builtin.Nat and doesn't import it", WRITES)),
    Mutant("support does", adding({"First": NUMBER, "Second": BORROWS}, root("First"), support("Second")), 1, ("CA99.Second uses Agda.Builtin.Nat and doesn't import it", WRITES)),
    Mutant("a number whose type nobody has imported yet", adding({"Second": NUMBER.replace("CA99.First", "CA99.Second"), "First": BORROWS.replace("CA99.Second", "CA99.First")}, root("First"), root("Second")), 2, (), ("NoBindingForBuiltin",)),
    Mutant("twin: the module reaches the type through another import", adding({"First": NUMBER, "Second": BORROWS.replace("import Agda.Primitive\n", "import Agda.Primitive\nimport CA99.First\n")}, root("First"), root("Second")), 0),
    Mutant("support declares primForce itself", adding({"Force": FORCES}, support("Force")), 1, ("CA99.Force declares the primitive primForce itself",)),
    Mutant("core binds a builtin itself", adding({"Literal": BINDS}, root("Literal")), 1, ("CA99.Literal binds the builtin FROMNAT itself",)),
    Mutant("twin: the same function without the binding", adding({"Literal": BINDS.replace("{-# BUILTIN FROMNAT number #-}\n", "")}, root("Literal")), 0),
    Mutant("the two programs declared core", programs_as_core, 1, (boundary("CA10F.Program", S),), roots=PROGRAMS),
    Mutant("core reaches CA10F.Program", adding({"Between": ["CA10F.Program"], "Proof": ["CA99.Between"]}, core("Between"), root("Proof")), 1,
           (boundary("CA99.Proof", "CA99.Between", "CA10F.Program"),), roots=PROGRAMS),
    Mutant("core reaches CA10J.Program", adding({"Between": ["CA10J.Program"], "Proof": ["CA99.Between"]}, core("Between"), root("Proof")), 1,
           (boundary("CA99.Proof", "CA99.Between", "CA10J.Program"),), roots=PROGRAMS),
    Mutant("twin: core reaches the search that the programs measure", adding({"Between": ["CA10J.Searches"], "Proof": ["CA99.Between"]}, core("Between"), root("Proof")), 0,
           roots=PROGRAMS),
)


def orders(start: Path, at: Path) -> tuple[bool, str]:
    """A core module with a forbidden import, visited first from support and then from core, and the other way round."""
    shutil.copytree(start, at, symlinks=True)
    adding({"Between": [S], "Print": ["CA99.Between"], "Proof": ["CA99.Between"]}, core("Between"), support("Print"), root("Proof"))(Copy(at / "agda"))
    inventory, _ = gate.read_inventory(gate.tsv_files(at / "agda" / gate.INVENTORY))
    pair = ["clients/CA99/Print.agda", "clients/CA99/Proof.agda"]
    one, two = (gate.judge(inventory, gate.collect(at / "agda", r)) for r in (pair, pair[::-1]))
    ok = one == two and [v.path for v in one.violations] == [("CA99.Print", "CA99.Between", S)] and not any(r.passed for r in one.roots)
    shutil.rmtree(at)
    return ok, f"{'ok    ' if ok else 'FAILED'}          {ORDERS}\n" + "".join(f"            {v}\n" for v in one.violations + (() if ok else two.violations))


ORDERS: Final = "support visited first, then core, and the reverse: one answer"


def closure(roots: Sequence[str]) -> dict[str, set[str]]:
    """The modules of the study that the roots reach, with their direct imports, by a reading of the text. It only chooses
    what goes into the copies: the gate finds any mistake in it."""
    out: dict[str, set[str]] = {}
    todo = list(roots)
    while todo:
        path = todo.pop()
        if path not in out:
            names = re.findall(r"^\s*(?:open )?import ([\w.]+)", (AGDA / path).read_text(), re.M)
            out[path] = {f"{d}/{n.replace('.', '/')}.agda" for n in names for d in ("src", "clients") if (AGDA / f"{d}/{n.replace('.', '/')}.agda").is_file()}
            todo += out[path]
    return out


def baseline(at: Path, roots: Sequence[str]) -> None:
    """A repository with a part of the study: these modules, all that they reach, and the job."""
    wanted = closure(roots)
    below = set().union(*(i for p, i in wanted.items() if p not in PROGRAMS))
    keep = [*wanted, "cleap-agda.agda-lib", "clients/clients.agda-lib", "test/refused/Postulate.agda", "caf3/gate.py", "caf3/shares.py", "caf3/cost.tsv", "caf3/audit.sh", "caf3/toolchain.nix", "caf3/src/Collect.hs"]
    keep += [p.relative_to(AGDA).as_posix() for d in ("caf1", "caf2") for p in (AGDA / d).rglob("*") if p.is_file()]
    agda = at / "agda"
    for path in keep:
        (agda / path).parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(AGDA / path, agda / path)
    for path in ("agda/scripts/check.sh", "scripts/change_routes.py", ".github/workflows/ci.yml"):
        (at / path).parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(REPO / path, at / path)
    inventory, _ = gate.read_inventory(gate.tsv_files(AGDA / gate.INVENTORY))
    lines = []
    for path in sorted(p for p, e in inventory.items() if p in keep or e.kind == "builtin"):
        e = inventory[path]
        kind = e.kind if gate.CLASS.get(e.kind) != "core" else "core" if path in below and path not in roots else "core-root"
        lines.append("\t".join(filter(None, (kind, path, e.options, e.reason))) + "\n")
    (agda / gate.INVENTORY).mkdir(parents=True)
    (agda / gate.INVENTORY / "study.tsv").write_text("".join(lines))
    (agda / gate.CHANGES).mkdir()
    (agda / gate.CHANGES / "OLD.tsv").write_text("# none yet\n")
    git(at, "init", "-q")
    commit(at)


def git(at: Path, *args: str) -> None:
    subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@t", "-c", "commit.gpgsign=false", *args], cwd=at, check=True, capture_output=True)


def commit(at: Path) -> None:
    git(at, "add", "-A", "-f")
    git(at, "commit", "-qm", "x")


def verdict(at: Path, job: str) -> str:
    """What `all green` says of a change to Agda alone, when the audit's verdict ended so."""
    needs = {j: {"result": "skipped", "outputs": {}} for j in ("build", "audit", "imports", "self-test")}
    needs |= {"scripts": {"result": "success", "outputs": {}}, "agda": {"result": "success", "outputs": {}},
              "agda-roots": {"result": "success", "outputs": {}}, "agda-verdict": {"result": job, "outputs": {}},
              "changes": {"result": "success", "outputs": {"lean": "false", "agda": "true"}}}
    r = subprocess.run([sys.executable, str(at / "scripts/change_routes.py"), "verdict"], env=os.environ | {"NEEDS": json.dumps(needs)}, capture_output=True, text=True)
    return f"{r.returncode} {r.stdout.strip()}"


def matches(parts: Sequence[str], lines: Sequence[str]) -> bool:
    """Each line has one of the parts, each part is in one line, and there are as many of the one as of the other."""
    return len(parts) == len(lines) and all(any(p in l for l in lines) for p in parts) and all(any(p in l for p in parts) for l in lines)


def attempt(m: Mutant, start: Path, at: Path) -> tuple[bool, str]:
    shutil.copytree(start, at, symlinks=True)
    m.change(Copy(at / "agda"))
    commit(at)
    base = "HEAD^1" if not (at / "agda/no-base").exists() else "0" * 40
    r = subprocess.run([str(at / "agda/scripts/check.sh"), "roots"], env=os.environ | {"CLEAP_AGDA_BASE": base}, stdin=subprocess.DEVNULL, capture_output=True, text=True)
    said = {k: [l[len(k):].strip() for l in r.stderr.splitlines() if l.startswith(k)] for k in ("FINDING", "NO VERDICT")}
    job = verdict(at, "success" if r.returncode == 0 else "failure")
    ok = (r.returncode == m.code and matches(m.findings, said["FINDING"]) and matches(m.unknown, said["NO VERDICT"])
          and job == ("0 all green" if m.code == 0 else "1 not green: agda-verdict: failure, must be success"))
    shutil.rmtree(at)
    text = f"{'ok    ' if ok else 'FAILED'}  exit {r.returncode}  {m.name}\n" + "".join(f"            {k}  {l}\n" for k, ls in said.items() for l in ls)
    return ok, text.replace(str(at), "$COPY") if ok else text + r.stdout + r.stderr


def main() -> int:
    ap = argparse.ArgumentParser(prog="mutants.py")
    ap.add_argument("--jobs", type=int, default=os.cpu_count() or 1)
    ap.add_argument("names", nargs="*")
    args = ap.parse_args()
    chosen = [m for m in MUTANTS if not args.names or m.name in args.names]
    if not chosen or set(args.names) - {m.name for m in chosen}:
        ap.error("no such mutant; they are: " + "; ".join(m.name for m in MUTANTS))
    with tempfile.TemporaryDirectory() as d, ThreadPoolExecutor(args.jobs) as pool:
        starts = {roots: Path(d) / f"start{i}" for i, roots in enumerate({m.roots: None for m in chosen})}
        for roots, at in starts.items():
            at.mkdir()
            baseline(at, roots)
        results = [pool.submit(orders, starts[SMALL], Path(d) / "orders")] if not args.names else []
        results += [pool.submit(attempt, m, starts[m.roots], Path(d) / f"copy{i}") for i, m in enumerate(chosen)]
        failed = 0
        for r in results:
            ok, text = r.result()
            failed += not ok
            print(text, end="", flush=True)
    print(f"mutants: {len(results) - failed} of {len(results)} as expected")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
