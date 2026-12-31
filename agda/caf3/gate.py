#!/usr/bin/env python3
"""The audit of the Agda study in two classes (step CAF3, doc/TASK-AGDA-AFTER-474.md; doc/reports/REPORT-CAF3.md).

The policy is that of doc/ARCHITECTURE.md, "Agda audit classes and strictness". Every Agda source and library file under
agda/ has one line in inventory/, by its path:

    core-root     verified core that the audit starts from
    core          verified core that some root reaches
    support-root  executable support that the audit starts from: it may use Agda.Builtin.Strict, and no core may import it
    support       executable support that some root reaches
    driver        a program's entry point, with input and output; it isn't --safe
    provisional   a module in a Cubical mode, whose theorems no audited module may use
    refused       a test that Agda must refuse
    adverse       a fixture about the known defects of Agda
    newer         a module for another Agda than the pinned one
    library       a library file, with its settings
    builtin       not a file: a module of Agda's own that core, or support alone, may import

The first four are audited, by Agda's own account of them (audit.sh). What a module may import depends on its own class, not
on that of the root from which it was reached. The other lines, and those of support, have a fourth column with the reason.

A file without a line, a line without a file and a file whose options aren't those of its line are findings. The audited
modules must be exactly those with a line of the first four kinds. Against the base commit a line may be added; to take one
away or change it needs a line in changes/ that the same change adds.

Usage:
    gate.py check [--base REVISION] [--result FILE]   everything; REVISION is what the change is compared with
    gate.py inventory [--base REVISION]               all but the audit: a second, and no Nix
    gate.py propose                                   lines for the files that have none, for a new file in inventory/
    gate.py --self-test
Exit codes: 0 passed. 1 findings: a rule is broken. 2 no verdict: something couldn't be established. Both fail a job.
"""
from __future__ import annotations

import argparse
import os
import re
import subprocess
import sys
import tempfile
from collections.abc import Callable, Iterable, Mapping, Sequence
from dataclasses import dataclass, replace
from pathlib import Path, PurePosixPath
from typing import Final, Literal, get_args

Kind = Literal["core-root", "core", "support-root", "support", "driver", "provisional", "refused", "adverse", "newer", "library", "builtin"]
KINDS: Final[tuple[Kind, ...]] = get_args(Kind)
Class = Literal["core", "support"]
CLASS: Final[Mapping[Kind, Class]] = {"core-root": "core", "core": "core", "support-root": "support", "support": "support"}
ROOTS: Final[frozenset[Kind]] = frozenset({"core-root", "support-root"})
WITHOUT_REASON: Final[frozenset[Kind]] = frozenset({"core-root", "core", "library"})

AUDITED_OPTIONS: Final = "--safe --cubical-compatible"
CUBICAL: Final = re.compile(r"--(erased-)?cubical(=\S+)?")     # a Cubical mode, which --cubical-compatible isn't
SOURCE: Final = re.compile(r"\.(agda|lagda(\.\w+)?)$")
LIBRARY: Final = re.compile(r"\.agda-lib$")
INVENTORY: Final = "caf3/inventory"
CHANGES: Final = "caf3/changes"
ADVERSE: Final = ("caf1", "caf2", "caf4")      # the steps about the defects of Agda


class NoVerdict(Exception):
    """Something couldn't be established. Never a pass, and never the same as a finding."""


@dataclass(frozen=True)
class Entry:
    kind: Kind
    path: str           # under agda/; of a builtin, its name
    options: str        # of a module: its OPTIONS pragmas; of a library file: its settings; of a builtin: the class that may import it
    reason: str = ""

    def state(self) -> str:
        return f"{self.kind} | {self.options}"


ABSENT: Final = "absent"


@dataclass(frozen=True)
class Change:
    path: str
    before: str     # Entry.state() or ABSENT
    after: str
    reason: str


Inventory = Mapping[str, Entry]


# Reading. Whatever isn't understood raises NoVerdict.

def rows(name: str, text: str, widths: Iterable[int]) -> list[list[str]]:
    out = []
    if text and not text.endswith("\n"):
        raise NoVerdict(f"{name}: the last line is cut")
    for n, line in enumerate(text.splitlines(), 1):
        if line.startswith("#") or not line:
            continue
        cells = line.split("\t")
        if len(cells) not in widths or any(c != c.strip() or not c for c in cells):
            raise NoVerdict(f"{name}:{n}: not a line of this file: {line!r}")
        out.append(cells)
    return out


def read_inventory(files: Mapping[str, str]) -> tuple[Inventory, list[str]]:
    """The inventory, a file for each step, and the paths that have two lines."""
    entries: dict[str, Entry] = {}
    findings = []
    for name, text in sorted(files.items()):
        for cells in rows(name, text, (3, 4)):
            kind = next((k for k in KINDS if k == cells[0]), None)
            if kind is None:
                raise NoVerdict(f"{name}: unknown kind {cells[0]!r}")
            entry = Entry(kind, *cells[1:])
            if not entry.reason and (kind not in WITHOUT_REASON and (kind, entry.options) != ("builtin", "core")):
                raise NoVerdict(f"{name}: a line of the kind {kind} needs a reason: {entry.path}")
            if entry.path in entries:
                findings.append(f"{entry.path} has two lines in the inventory")
            entries[entry.path] = entry
    return entries, findings


def read_changes(files: Mapping[str, str]) -> frozenset[Change]:
    return frozenset(Change(*cells) for name, text in files.items() for cells in rows(name, text, (4,)))


def options_of(text: str) -> str:
    """The OPTIONS pragmas of a module, wherever they stand before it and on however many lines."""
    found: list[str] = []
    i = 0
    while i < len(text):
        if text[i].isspace():
            i += 1
        elif text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
        elif text.startswith("{-", i):
            depth, j = 1, i + 2
            while depth:
                step = re.compile(r"\{-|-\}").search(text, j)
                if step is None:
                    raise NoVerdict("a comment or pragma doesn't end")
                depth += 1 if step.group() == "{-" else -1
                j = step.end()
            pragma = re.fullmatch(r"\{-#\s*OPTIONS\s(.*?)#-\}", text[i:j], re.S)
            if pragma:
                found += pragma.group(1).split()
            i = j
        else:
            break
    if len(re.findall(r"\{-#\s*OPTIONS\b", text)) != len(re.findall(r"\{-#\s*OPTIONS\b", text[:i])):
        raise NoVerdict("an OPTIONS pragma stands after the module's beginning")
    if re.search(r"\{-#\s*OPTIONS\b", re.sub(r"\{-#\s*OPTIONS\s.*?#-\}", "", text[:i], flags=re.S)):
        raise NoVerdict("an OPTIONS pragma isn't understood")
    return " ".join(found) or "none"


def settings_of(text: str) -> str:
    """The settings of a library file, on one line."""
    return "; ".join(" ".join(line.split()) for line in text.splitlines() if line.strip() and not line.lstrip().startswith("--"))


def scan(agda: Path) -> tuple[dict[str, str], list[str]]:
    """The options of every source and library file under agda/, and the files that can't be read."""
    options: dict[str, str] = {}
    findings = []

    def stop(e: OSError) -> None:
        raise NoVerdict(str(e))

    for directory, below, names in os.walk(agda, onerror=stop):
        # Interfaces are Agda's own, and it checks them against the sources.
        below[:] = sorted(b for b in below if b != "_build")
        for name in sorted(below + names):
            p = Path(directory) / name
            path = p.relative_to(agda).as_posix()
            if p.is_symlink():
                findings.append(f"{path} is a symbolic link")
            elif not (SOURCE.search(name) or LIBRARY.search(name)):
                continue
            elif not p.is_file():
                findings.append(f"{path} isn't a file")
            elif SOURCE.search(name) and not name.endswith(".agda"):
                findings.append(f"{path} is a literate source, whose options this gate doesn't read")
            else:
                try:
                    text = p.read_text(encoding="utf-8")
                    options[path] = settings_of(text) if LIBRARY.search(name) else options_of(text)
                except (NoVerdict, UnicodeDecodeError) as e:
                    findings.append(f"{path}: {e}")
    return options, findings


# The rules, as functions of what was read.

def misplaced(e: Entry) -> str | None:
    """Why an entry can't be of its kind: so no line of the inventory hides an audited module under another name."""
    if e.kind == "builtin":
        named = e.path.startswith("Agda.") and "/" not in e.path and e.options in get_args(Class)
        return None if named else "a builtin is a module of Agda's own, for core or for support"
    top = PurePosixPath(e.path).parts[0]
    in_project = top in ("src", "clients") and not e.path.startswith("clients/main/")
    flags = e.options.split()
    cubical = any(CUBICAL.fullmatch(f) for f in flags)
    if (e.kind == "library") != bool(LIBRARY.search(e.path)):
        return "library files, and no others, are of the kind library"
    if e.kind in CLASS:
        if not in_project:
            return "an audited module lies under src/ or clients/"
        if e.options != AUDITED_OPTIONS:
            return f"an audited module has the options {AUDITED_OPTIONS} and no others"
    if e.kind == "provisional" and not (in_project and cubical and "--safe" in flags):
        return "a provisional module lies under src/ or clients/, is --safe and in a Cubical mode"
    if e.kind == "driver" and (in_project or top in ("test", "caf1", "caf2", "newer") or "--safe" in flags):
        return "a driver lies outside src/ and clients/, but for clients/main/, and isn't --safe"
    if e.kind == "refused" and not e.path.startswith("test/refused/"):
        return "a refused test lies under test/refused/"
    if e.kind == "adverse" and top not in ADVERSE:
        return f"an adverse fixture lies under {' or '.join(d + '/' for d in ADVERSE)}"
    if e.kind == "newer" and top != "newer":
        return "a module for another Agda lies under newer/"
    return None


def against_tree(inventory: Inventory, options: Mapping[str, str]) -> list[str]:
    files = {p for p, e in inventory.items() if e.kind != "builtin"}
    out = [f"{p} is new and has no line in the inventory (gate.py propose)" for p in sorted(options.keys() - files)]
    out += [f"{p} is in the inventory as {inventory[p].kind}, and there is no such file" for p in sorted(files - options.keys())]
    for p in sorted(options.keys() & files):
        if options[p] != inventory[p].options:
            out.append(f"{p} has other options than its line: {options[p]!r}, not {inventory[p].options!r}")
    return out + [f"{e.path}: {why}" for e in inventory.values() if (why := misplaced(e))]


def needs_reason(before: str, after: str) -> bool:
    """A new line is free, but for a builtin, which widens what is trusted. So is a stricter kind: a root in place of a module
    that a root reaches, and core in place of support."""
    if before == after:
        return False
    if before == ABSENT:
        return after.startswith("builtin ")
    stricter = {"core": {"core-root"}, "support": {"support-root", "core", "core-root"}, "support-root": {"core-root"}}
    (kind, options), (new, new_options) = before.split(" | ", 1), after.split(" | ", 1) if after != ABSENT else (ABSENT, "")
    return options != new_options or new not in stricter.get(kind, set())


def against_base(old: Inventory, new: Inventory, old_changes: frozenset[Change], new_changes: frozenset[Change]) -> tuple[list[str], list[str]]:
    """What differs from the base commit's inventory, for the log, and the findings."""
    diff, findings = [], []
    fresh = {(c.path, c.before, c.after): c for c in new_changes - old_changes}
    for path in sorted(old.keys() | new.keys()):
        before = old[path].state() if path in old else ABSENT
        after = new[path].state() if path in new else ABSENT
        if before == after:
            continue
        given = fresh.pop((path, before, after), None)
        diff.append(f"{path}: {before} -> {after}" + (f" ({given.reason})" if given else ""))
        if given is None and needs_reason(before, after):
            findings.append(f"{path} went from {before!r} to {after!r}, and no line that this change adds in {CHANGES}/ says why")
    findings += [f"{CHANGES}/ explains a change that isn't made: {p}, {b!r} to {a!r}" for p, b, a in sorted(fresh)]
    findings += [f"{CHANGES}/ has lost its line for {c.path}: they are kept" for c in sorted(old_changes - new_changes, key=lambda c: c.path)]
    return diff, findings


# The evidence, and the policy.

@dataclass(frozen=True)
class Evidence:
    core_builtins: frozenset[str]           # CAF2's list
    roots: Mapping[str, str]                # path, name
    projects: Mapping[str, str]             # the study's modules: name, path
    builtins: frozenset[str]                # Agda's own, and
    libraries: frozenset[str]               # those of a library outside the study
    imports: Mapping[str, frozenset[str]]   # what each module imports itself
    breaches: frozenset[tuple[str, str]]    # module, what no audited module may do


def read_evidence(code: int, out: str, err: str, asked: Iterable[str]) -> Evidence:
    """Believes the evidence only if it is whole, closed under imports and about the roots that were asked for."""
    last = err.strip().splitlines()[-1] if err.strip() else "it said nothing"
    if code != 0:
        raise NoVerdict(f"the collector of evidence ended with exit code {code}: {last}")
    lines = [l.split("\t") for l in out.splitlines()]
    if not out.endswith("\n") or len(lines) < 2 or lines[0][0] != "caf3-evidence-1" or lines[-1] != ["end", str(len(lines) - 1)]:
        raise NoVerdict(f"the evidence isn't whole: {last}")
    core: set[str] = set()
    roots: dict[str, str] = {}
    kinds: dict[str, tuple[str, str]] = {}
    imports: dict[str, set[str]] = {}
    breaches: set[tuple[str, str]] = set()
    for cells in lines[1:-1]:
        match cells:
            case ["core-builtin", name]:
                core.add(name)
            case ["root", path, name] if path not in roots:
                roots[path] = name
            case ["module", name, "Project" | "Builtin" | "Library" as kind, path] if name not in kinds and (kind == "Project") == path.startswith("$PILOT/"):
                kinds[name] = (kind, path.removeprefix("$PILOT/"))
            case ["import", name, other]:
                imports.setdefault(name, set()).add(other)
            case ["trusted", _, _]:
                pass
            case ["breach", name, what]:
                breaches.add((name, what))
            case _:
                raise NoVerdict(f"the evidence has a line that isn't understood: {cells}")
    if sorted(roots) != sorted(asked):
        raise NoVerdict("the evidence is about other roots than those asked for")
    named = imports.keys() | {o for os in imports.values() for o in os} | {m for m, _ in breaches}
    if not core or not named <= kinds.keys() or any(kinds.get(name) != ("Project", path) for path, name in roots.items()):
        raise NoVerdict("the evidence isn't closed: it speaks of a module that it doesn't describe")
    of_kind = {k: {m: path for m, (kind, path) in kinds.items() if kind == k} for k in ("Project", "Builtin", "Library")}
    if len(set(of_kind["Project"].values())) != len(of_kind["Project"]):
        raise NoVerdict("the evidence has two modules from one file")
    out_ = Evidence(frozenset(core), roots, of_kind["Project"], frozenset(of_kind["Builtin"]), frozenset(of_kind["Library"]),
                    {m: frozenset(imports.get(m, ())) for m in kinds}, frozenset(breaches))
    if set(reached(out_.imports, roots.values())) != kinds.keys():
        raise NoVerdict("the evidence isn't closed: it describes a module that no root reaches")
    return out_


def reached(imports: Mapping[str, frozenset[str]], starts: Iterable[str]) -> dict[str, tuple[str, ...]]:
    """Every module that the starts reach, with a shortest path. The order of the starts makes no difference."""
    paths: dict[str, tuple[str, ...]] = {s: (s,) for s in sorted(starts)}
    level = list(paths)
    while level:
        found: dict[str, tuple[str, ...]] = {}
        for m in level:
            for i in sorted(imports[m]):
                if i not in paths and (i not in found or paths[m] + (i,) < found[i]):
                    found[i] = paths[m] + (i,)
        paths |= found
        level = sorted(found)
    return paths


@dataclass(frozen=True, order=True)
class Violation:
    at: str                 # the module that breaks a rule
    why: str
    path: tuple[str, ...]   # from a root to it, and on to what it may not import

    def __str__(self) -> str:
        return f"{self.at} {self.why} [{' -> '.join(self.path)}]"


@dataclass(frozen=True)
class RootResult:
    path: str
    cls: Class
    passed: bool
    modules: tuple[str, ...]
    builtins: tuple[str, ...]


@dataclass(frozen=True)
class Judgement:
    roots: tuple[RootResult, ...]
    violations: tuple[Violation, ...]
    exceptions: tuple[tuple[str, str], ...]     # a support module, and the builtin that core couldn't import


def judge(inventory: Inventory, ev: Evidence) -> Judgement:
    """The policy. Every module is held to its own class at each of its imports; the root plays no part but to show a path.
    A core module so has nothing but core and core's builtins below it, by induction on the imports."""
    allowed: dict[Class, set[str]] = {c: {e.path for e in inventory.values() if e.kind == "builtin" and e.options in ("core", c)} for c in ("core", "support")}
    if allowed["core"] != ev.core_builtins:
        raise NoVerdict(f"the inventory's builtins for core aren't CAF2's: {sorted(allowed['core'] ^ ev.core_builtins)}")
    kind = {m: inventory[p].kind if p in inventory else None for m, p in ev.projects.items()}
    paths = reached(ev.imports, ev.roots.values())
    violations = {Violation(m, what, paths[m]) for m, what in ev.breaches}
    exceptions: set[tuple[str, str]] = set()
    for m in ev.projects:
        k = kind[m]
        cls = CLASS.get(k) if k else None
        if cls is None:
            if m in ev.roots.values():
                raise NoVerdict(f"{m} is audited and has no class")
            continue        # each of its importers breaks a rule
        for i in ev.imports[m]:
            if i in ev.builtins:
                for b, way in reached({x: ev.imports[x] for x in ev.builtins}, [i]).items():
                    if b not in allowed[cls]:
                        extra = ", which only executable support may use" if b in allowed["support"] else ""
                        violations.add(Violation(m, f"is {cls} and imports {b}{extra}" if b == i else f"is {cls} and reaches {b} through {i}{extra}", paths[m] + way))
                    elif b not in allowed["core"]:
                        exceptions.add((m, b))
            elif i in ev.libraries:
                violations.add(Violation(m, f"imports {i}, of a library outside the study", paths[m] + (i,)))
            else:
                other = kind[i]
                if other is None or other not in CLASS:
                    violations.add(Violation(m, f"imports {i}, which is {'of the kind ' + other if other else 'not in the inventory'}", paths[m] + (i,)))
                elif cls == "core" and CLASS[other] == "support":
                    violations.add(Violation(m, f"is core and imports {i}, which is executable support", paths[m] + (i,)))
    broken = {v.at for v in violations}
    results = []
    for path, name in sorted(ev.roots.items()):
        below = reached(ev.imports, [name])
        results.append(RootResult(path, CLASS[inventory[path].kind], broken.isdisjoint(below), tuple(sorted(m for m in below if m in ev.projects)),
                                  tuple(sorted(m for m in below if m in ev.builtins))))
    return Judgement(tuple(results), tuple(sorted(violations)), tuple(sorted(exceptions)))


def uncovered(inventory: Inventory, ev: Evidence) -> list[str]:
    seen = set(ev.projects.values())
    return [f"{p} is {CLASS[e.kind]}, and no root reaches it: make it a root" for p, e in sorted(inventory.items()) if e.kind in CLASS and p not in seen]


def result_file(revision: str, inventory: Inventory, j: Judgement) -> str:
    lines = [["caf3-result-1", revision], ["options", AUDITED_OPTIONS, "with -W error"]]
    lines += [["builtin", e.options, p, e.reason or "CAF2's list"] for p, e in sorted(inventory.items()) if e.kind == "builtin"]
    lines += [["root", r.path, r.cls, "passed" if r.passed else "FAILED", " ".join(r.modules), " ".join(r.builtins)] for r in j.roots]
    lines += [["exception", m, b] for m, b in j.exceptions]
    lines += [["violation", v.at, v.why, " -> ".join(v.path)] for v in j.violations]
    return "".join("\t".join(l) + "\n" for l in lines + [["end", str(len(lines))]])


# Files, git and processes.

def tsv_files(directory: Path) -> dict[str, str]:
    if not directory.is_dir():
        raise NoVerdict(f"no directory {directory}")
    return {p.name: p.read_text(encoding="utf-8") for p in directory.iterdir() if p.suffix == ".tsv"}


def git(cwd: Path, *args: str) -> str:
    r = subprocess.run(["git", *args], cwd=cwd, capture_output=True, text=True)
    if r.returncode:
        raise NoVerdict(f"git {' '.join(args[:2])}: {r.stderr.strip()}")
    return r.stdout


def tsv_at(agda: Path, revision: str, directory: str) -> dict[str, str]:
    """The same files at a revision; none, if it has no such directory. A revision that isn't there is no verdict."""
    commit = git(agda, "rev-parse", "--verify", "--end-of-options", revision + "^{commit}").strip()
    # From inside agda/, so that paths are relative to it.
    names = [n for n in git(agda, "ls-tree", "-z", "--name-only", commit, f"./{directory}/").split("\0") if n.endswith(".tsv")]
    return {PurePosixPath(n).name: git(agda, "show", f"{commit}:./{n}") for n in names}


def collect(agda: Path, roots: Sequence[str]) -> Evidence:
    if not roots:
        raise NoVerdict("the inventory has no root")
    r = subprocess.run([str(agda / "caf3/audit.sh"), *roots], stdin=subprocess.DEVNULL, capture_output=True, text=True)
    if r.returncode != 0:                          # the verdict quotes the last line only, which may not say what went wrong
        print("the end of what the collector said:", *r.stderr.splitlines()[-40:], sep="\n  ", file=sys.stderr)
    return read_evidence(r.returncode, r.stdout, r.stderr, roots)


def revision_of(agda: Path) -> str:
    try:
        changed = git(agda, "status", "--porcelain", "--", ".").strip()
        return git(agda, "rev-parse", "HEAD").strip() + (" with uncommitted changes under agda/" if changed else "")
    except NoVerdict:
        return "unknown"


def check(agda: Path, base: str | None, audited: bool, result: Path | None, evidence: Callable[[Path, Sequence[str]], Evidence] = collect) -> int:
    """`evidence` is one run of the collector, or what CI's jobs collected, one for each share (shares.py)."""
    findings: list[str] = []
    unknown: list[str] = []

    def establish(what: str, act: Callable[[], list[str]]) -> None:
        try:
            findings.extend(act())
        except (NoVerdict, OSError, UnicodeDecodeError) as e:
            unknown.append(f"{what}: {e}")

    inventory: Inventory = {}

    def tree() -> list[str]:
        nonlocal inventory
        inventory, twice = read_inventory(tsv_files(agda / INVENTORY))
        options, unreadable = scan(agda)
        count = {k: sum(e.kind == k for e in inventory.values()) for k in KINDS}
        print("inventory: " + ", ".join(f"{n} {k}" for k, n in count.items()))
        return twice + unreadable + against_tree(inventory, options)

    def history() -> list[str]:
        assert base is not None
        old_files = tsv_at(agda, base, INVENTORY)
        if not old_files:
            print(f"changes: {base} has no inventory, so there is nothing to compare")
            return []
        diff, out = against_base(read_inventory(old_files)[0], inventory, read_changes(tsv_at(agda, base, CHANGES)), read_changes(tsv_files(agda / CHANGES)))
        print(f"changes: {len(diff)} against {base}" + "".join("\n  " + d for d in diff))
        return out

    establish("the inventory", tree)
    if base is None:
        print("changes: not compared, since no base was given")
    elif not unknown:
        establish("the comparison with the base", history)

    def audit() -> list[str]:
        ev = evidence(agda, sorted(e.path for e in inventory.values() if e.kind in ROOTS))
        j = judge(inventory, ev)
        for c in get_args(Class):
            mine = [r for r in j.roots if r.cls == c]
            print(f"audit: {len(mine)} {c} roots, {sum(r.passed for r in mine)} passed")
        print(f"audit: {len(ev.projects)} modules of the study reached" + "".join(f"\n  {m} uses {b}, as executable support may" for m, b in j.exceptions))
        if result is not None:
            result.write_text(result_file(revision_of(agda), inventory, j))
        return [str(v) for v in j.violations] + uncovered(inventory, ev)

    if not audited:
        print("audit: left out")
    elif not unknown:
        establish("the audit", audit)
    for f in findings:
        print(f"FINDING     {f}", file=sys.stderr)
    for u in unknown:
        print(f"NO VERDICT  {u}", file=sys.stderr)
    if unknown:
        print("gate: no verdict, which isn't a pass", file=sys.stderr)
        return 2
    print(f"gate: {len(findings)} findings" if findings else "gate: passed", file=sys.stderr if findings else sys.stdout)
    return 1 if findings else 0


def propose(agda: Path) -> int:
    """`core-root` is the default for a module with the audited options, since the audit refuses it if that is wrong."""
    inventory, _ = read_inventory(tsv_files(agda / INVENTORY))
    options, _ = scan(agda)
    for path in sorted(options.keys() - inventory.keys()):
        fits: list[Kind] = [k for k in KINDS if k not in ("core", "support", "support-root") and misplaced(Entry(k, path, options[path])) is None]
        kind = fits[0] if len(fits) == 1 else "?"
        print("\t".join([kind, path, options[path]] + ([] if kind in WITHOUT_REASON else ["(the reason)"])))
    return 0


# ---------------------------------------------------------------------------------------------------------------

def self_test() -> int:
    """The rules, without Nix or Agda. mutants.py tries the whole gate on changed copies of the study."""
    core = AUDITED_OPTIONS
    for text, want in (
            ("{-# OPTIONS --safe --cubical-compatible #-}\nmodule A where\n", core),
            ("-- first\n{- a {- nested -} comment -}\n{-# OPTIONS --safe\n   --cubical-compatible\n  -WnoX #-}\nmodule A where", core + " -WnoX"),
            ("{-# OPTIONS --safe #-} {-# OPTIONS --cubical-compatible #-}\nmodule A where\n", core),
            ("{-# BUILTIN X x #-}\n{-# OPTIONS -WnoX #-}\nmodule A where\n", "-WnoX"),
            ("module A where\n", "none"), ("", "none"), ("--x", "none")):
        assert options_of(text) == want, (text, options_of(text))
    for text in ("{-# OPTIONS --safe", "module A where\n{-# OPTIONS -WnoX #-}\n", "{- {-# OPTIONS -WnoX #-}", "{- {-# OPTIONS -WnoX\n -} -} #-}\nmodule A where"):
        try:
            got = options_of(text)
        except NoVerdict:
            continue
        raise AssertionError((text, got))

    # A root of each class, a module below each, one outside both classes, and the builtins.
    a, b = Entry("core-root", "src/A.agda", core), Entry("core", "src/B.agda", core)
    p, q = Entry("support-root", "clients/P.agda", core, "timing"), Entry("support", "clients/Q.agda", core, "timing")
    c, lib = Entry("provisional", "src/C.agda", "--safe --cubical", "Cubical"), Entry("library", "x.agda-lib", "name: x; flags: --safe -W error")
    prim, nat, strict = Entry("builtin", "Agda.Primitive", "core"), Entry("builtin", "Agda.Builtin.Nat", "core"), Entry("builtin", "Agda.Builtin.Strict", "support", "forcing")
    good = {e.path: e for e in (a, b, p, q, c, lib, prim, nat, strict)}

    def line(e: Entry) -> str:
        return "\t".join(filter(None, (e.kind, e.path, e.options, e.reason))) + "\n"

    assert read_inventory({"x.tsv": "# a comment\n\n" + "".join(map(line, good.values()))}) == (good, [])
    assert read_inventory({"x.tsv": line(a), "y.tsv": line(replace(a, kind="core"))})[1]
    for broken in (line(a)[:-1], "\n".join(line(a).split("\t")), line(a).replace("core-root", "roots"), line(p).replace("\ttiming", ""), line(c).replace("\tCubical", ""),
                   line(strict).replace("\tforcing", ""), line(a).replace("\t", "\t\t"), "? \tx\ty\n", line(a).replace("\n", "\tx\ty\n")):
        try:
            read_inventory({"x.tsv": broken})
        except NoVerdict:
            continue
        raise AssertionError(broken)

    files = {e.path: e.options for e in good.values() if e.kind != "builtin"}
    assert against_tree(good, files) == []
    for path in files:
        rest = {x: o for x, o in files.items() if x != path}
        assert len(against_tree(good, rest)) == 1 == len(against_tree({x: e for x, e in good.items() if x != path}, files))
        assert len(against_tree(good, files | {path: files[path] + " -WnoX"})) == 1
    # No kind takes in a module of another one: what lies with the study and has the audited options is audited.
    audited = {"core-root", "core", "support-root", "support"}
    outside: set[str] = set()
    for e, kinds in ((a, audited), (c, {"provisional"}), (lib, {"library"}), (strict, {"builtin"}), (replace(strict, options="any"), outside),
                     (replace(a, path="clients/main/M.agda", options="--cubical-compatible"), {"driver"}),
                     (replace(a, path="clients/main/M.agda"), outside), (replace(a, path="caf9/M.agda"), outside),
                     (replace(a, options=core + " -WnoX"), outside), (replace(a, options="--cubical-compatible"), outside),
                     (replace(a, path="test/refused/M.agda"), {"refused"}), (replace(a, path="caf1/probes/M.agda"), {"adverse"}),
                     (replace(a, path="newer/src/M.agda"), {"newer"}), (replace(a, path="ca10x/Main.agda", options="--cubical-compatible"), {"driver"})):
        assert {k for k in KINDS if (k == "builtin") == (e.kind == "builtin") and misplaced(replace(e, kind=k)) is None} == kinds, e

    none: frozenset[Change] = frozenset()

    def without(e: Entry) -> dict[str, Entry]:
        return {x: y for x, y in good.items() if y != e}

    def with_(e: Entry) -> dict[str, Entry]:
        return good | {e.path: e}

    assert against_base(good, good, none, none) == ([], [])
    for free in ((without(a), good), (without(p), good), (good, with_(replace(b, kind="core-root"))), (good, with_(replace(q, kind="support-root"))),
                 (good, with_(replace(p, kind="core-root"))), (good, with_(replace(q, kind="core")))):
        assert against_base(*free, none, none)[1] == []
    assert against_base(without(strict), good, none, none)[1]
    for new in [without(e) for e in good.values()] + [with_(replace(e, options=e.options + " -WnoX")) for e in good.values()] \
            + [with_(replace(a, kind=k)) for k in KINDS if k != "core-root"] + [with_(replace(p, kind="support")), with_(replace(nat, options="support"))]:
        path = next(x for x in good if good.get(x) != new.get(x))
        assert len(against_base(good, new, none, none)[1]) == 1, new.get(path)
        change = Change(path, good[path].state(), new[path].state() if path in new else ABSENT, "because")
        assert against_base(good, new, none, frozenset({change}))[1] == []
        # The same line can't be used again, taken out, or left without its change.
        assert against_base(good, new, frozenset({change}), frozenset({change}))[1]
        assert against_base(good, good, none, frozenset({change}))[1] and against_base(good, good, frozenset({change}), none)[1]

    def modules(imports: Mapping[str, Sequence[str]]) -> list[str]:
        """Lines of evidence. A, B, P, Q and C are the files above."""
        place = {e.path[:-5].split("/")[1]: e.path for e in (a, b, p, q, c)} | {"N": "src/N.agda"}
        return [f"module\t{m}\t" + (f"Builtin\t$AGDA/{m}.agda" if m.startswith("Agda.") else f"Library\t/lib/{m}.agda" if m.startswith("Cubical.") else f"Project\t$PILOT/{place[m]}")
                for m in imports] + [f"import\t{m}\t{i}" for m, is_ in imports.items() for i in is_]

    def report(imports: Mapping[str, Sequence[str]], *more: str, roots: Sequence[str] = ("A", "P")) -> str:
        path = {"A": a.path, "P": p.path}
        ls = ["caf3-evidence-1\tx\ty", "core-builtin\tAgda.Primitive", "core-builtin\tAgda.Builtin.Nat", *(f"root\t{path[r]}\t{r}" for r in roots), *modules(imports), *more]
        return "".join(l + "\n" for l in ls) + f"end\t{len(ls)}\n"

    asked = [a.path, p.path]
    fine: dict[str, Sequence[str]] = {"A": ["B"], "B": ["Agda.Builtin.Nat"], "P": ["Q", "B"], "Q": ["Agda.Builtin.Strict"],
                                      "Agda.Builtin.Nat": ["Agda.Primitive"], "Agda.Builtin.Strict": ["Agda.Primitive"], "Agda.Primitive": []}

    def judged(imports: Mapping[str, Sequence[str]], *more: str) -> tuple[list[tuple[str, tuple[str, ...]]], list[bool]]:
        """Where the rules are broken, with the path, and which roots pass. The order of the roots must make no difference."""
        one, two = (judge(good, read_evidence(0, report(imports, *more, roots=r), "", asked)) for r in (("A", "P"), ("P", "A")))
        assert one == two
        return [(v.at, v.path) for v in one.violations], [r.passed for r in one.roots]

    assert [r.path for r in judge(good, read_evidence(0, report(fine), "", asked)).roots] == [p.path, a.path]     # so [P, A] below
    assert judged(fine) == ([], [True, True])
    whole = judge(good, read_evidence(0, report(fine), "", asked))
    assert whole.exceptions == (("Q", "Agda.Builtin.Strict"),) and uncovered(good, read_evidence(0, report(fine), "", asked)) == []
    S = "Agda.Builtin.Strict"
    assert judged({**fine, "A": ["B", S]}) == ([("A", ("A", S))], [True, False])
    assert judged({**fine, "B": ["Agda.Builtin.Nat", S]}) == ([("B", ("A", "B", S))], [False, False])     # a support root doesn't excuse it
    assert judged({**fine, "A": ["B", "Q"]}) == ([("A", ("A", "Q"))], [True, False])
    assert judged({**fine, "A": ["P"]}) == ([("A", ("A", "P"))], [True, False])
    assert judged({**fine, "Q": []} | {"A": ["B", "Q"]} | {"P": ["Q", "B", S]}) == ([("A", ("A", "Q"))], [True, False])    # Q uses no extra builtin
    assert judged({**fine, "Q": [S, "A"]}) == ([], [True, True])        # the edge the other way round
    assert judged({**fine, "Agda.Builtin.Nat": [S]}) == ([("B", ("A", "B", "Agda.Builtin.Nat", S))], [False, False])
    for bad in ("Agda.Builtin.IO", "Cubical.Core", "C", "N"):
        assert judged({**fine, "Q": [S, bad], bad: []}) == ([("Q", ("P", "Q", bad))], [False, True]), bad
    assert judged(fine, "breach\tB\tpostulates x") == ([("B", ("A", "B"))], [False, False])
    assert judged(fine, "breach\tAgda.Builtin.Strict\tisn't --safe") == ([(S, ("P", "Q", S))], [False, True])
    assert len(uncovered(with_(replace(a, path="src/D.agda")), read_evidence(0, report(fine), "", asked))) == 1
    text = result_file("r", good, whole)
    assert text.endswith(f"end\t{len(text.splitlines()) - 1}\n") and "FAILED" not in text

    def no_verdict(act: Callable[[], object]) -> None:
        try:
            act()
        except NoVerdict:
            return
        raise AssertionError("a verdict")

    text = report(fine)
    for code in (1, 2, 42, 137, -11, 255):
        no_verdict(lambda: read_evidence(code, text, "", asked))
    for n in range(len(text)):      # cut anywhere
        no_verdict(lambda: read_evidence(0, text[:n], "", asked))
    body = text.splitlines()[:-1]
    for n, l in enumerate(body):    # a line lost, though the count fits
        less = body[:n] + body[n + 1:]
        if l.split("\t")[0] in ("root", "module", "core-builtin") or n == 0:
            no_verdict(lambda: judge(good, read_evidence(0, "\n".join(less) + f"\nend\t{len(less)}\n", "", asked)))
    for others in ([], [a.path], [*asked, b.path]):
        no_verdict(lambda: read_evidence(0, text, "", others))
    for extra in ("something else", f"root\t{a.path}\tA", "module\tA\tProject\t$PILOT/src/A.agda", "module\tX\tProject\tsrc/X.agda", "import\tA\tX", "breach\tX\ty",
                  "module\tN\tProject\t$PILOT/src/N.agda"):
        no_verdict(lambda: read_evidence(0, report(fine, extra), "", asked))
    no_verdict(lambda: judge(without(nat), read_evidence(0, text, "", asked)))
    no_verdict(lambda: judge(with_(replace(strict, options="core")), read_evidence(0, text, "", asked)))

    with tempfile.TemporaryDirectory() as d:
        agda = Path(d)
        for path, content in (("src/A.agda", "module A where\n"), ("src/deep/B.lagda.md", ""), ("x.agda-lib", "name: x\n"), ("src/note.txt", ""), ("_build/C.agda", "")):
            (agda / path).parent.mkdir(parents=True, exist_ok=True)
            (agda / path).write_text(content)
        (agda / "src/L.agda").symlink_to("A.agda")
        found, unreadable = scan(agda)
        assert found == {"src/A.agda": "none", "x.agda-lib": "name: x"} and len(unreadable) == 2, (found, unreadable)
    print("gate: self-test ok")
    return 0


def main(argv: list[str]) -> int:
    agda = Path(__file__).resolve().parent.parent
    if argv == ["--self-test"]:
        return self_test()
    ap = argparse.ArgumentParser(prog="gate.py")
    sub = ap.add_subparsers(dest="command", required=True)
    for name in ("check", "inventory"):
        c = sub.add_parser(name)
        c.add_argument("--base")
        if name == "check":
            c.add_argument("--result", type=Path)
    sub.add_parser("propose")
    args = ap.parse_args(argv)
    if args.command == "propose":
        return propose(agda)
    return check(agda, args.base, args.command == "check", args.result if args.command == "check" else None)


if __name__ == "__main__":
    try:
        sys.exit(main(sys.argv[1:]))
    except Exception as e:      # Python would end with 1, which means findings
        print(f"NO VERDICT  the gate itself failed: {type(e).__name__}: {e}", file=sys.stderr)
        sys.exit(2)
