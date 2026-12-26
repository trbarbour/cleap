#!/usr/bin/env python3
"""Step I30: which Lean files are tracked, and reached by no build? **Read-only, offline, advice only.** Usage, in a clone:

    scripts/i30/census.py [--against BASE] [--built DIR] [--json] [--all] [REV]      REV: HEAD if not given

    --against   splits the findings into those that BASE has too and those that REV introduces
    --built     compares with the compiled modules under DIR (`.lake/build/lib/lean` of a build of REV)
    --all       a line for each file, and not only for the findings

It reads the two commits and no worktree, so files that aren't committed aren't seen, and it compiles nothing. For each tracked
Lean file it says three separate things:

    build    the least far-fetched way in which something elaborates it, from the import graph:
             default    a default target of the repository's package reaches it: `lake build`, so CI's job `build`
             explicit   no default target does, but a script or workflow names a target that does (`by` says which, and how often)
             package    a target of a Lake package of its own under scripts/ reaches it
             script     no target does, but a script or workflow names the file; it may read it as text only
             document   only a document, or the file's own text, names it: somebody runs it by hand
             NONE       nothing at all: a finding
    elaborating a test module runs its checks (`#guard`, `#guard_msgs`, proofs). An executable that is built isn't thereby run.
    audit    whether `lake test` loads it, and whether the audit of generated code (`Cleap.Bridge.AuditAll`) has it in scope
    checks   how many of its lines begin with a command that can fail on a wrong answer. A count of words, no measure of worth

    exit 0   no finding (with --against: none introduced)     1   a finding     2   it can't be told (a commit, a header, a lakefile)

Findings are of two kinds. OMISSION: a file of the project proper that no check of a change elaborates. STRAY: a file under
scripts/ that nothing names. doc/reports/REPORT-I30.md says what was measured, and what this can't see.
"""
from __future__ import annotations

import argparse
import dataclasses
import json
import re
import subprocess
import sys
import tomllib
from collections.abc import Iterable, Mapping
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path, PurePosixPath
from typing import Any, Final, Literal

sys.dont_write_bytecode = True      # the checkout that this runs from is somebody's worktree
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import lean_header     # noqa: E402

Build = Literal["default", "explicit", "package", "script", "document", "NONE"]
Often = Literal["each change", "weekly", "by hand"]
Role = Literal["library", "example", "fixture", "generated", "test root", "unlisted", "script"]
Finding = Literal["OMISSION", "STRAY"]

LAKEFILE: Final = "lakefile.toml"
OUTSIDE: Final = "scripts/"                      # `lake exe inventory` doesn't look here either (`excludedDirs`)
TEST_ROOTS: Final = frozenset({"CleapTests.lean"})
# Written by scripts, and not by hand: gen-e3-company.py's, and those of `Audit.Inventory.generatedFiles`.
GENERATED: Final = frozenset({"Cleap/Bridge/E3CompanyV5.lean", "Cleap/Bridge/E3CompanyV7.lean", "Cleap/Bridge/AuditAllImports.lean",
                              "Cleap/Bridge/E5Fixtures.lean", "Audit/InventoryExamples.lean"})
AUDIT_JOB: Final = "Cleap.Bridge.AuditAll"
CHECK: Final = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:private |protected |public )*(?:theorem|lemma|example|instance|#\w+)\b", re.M)


class Unknown(Exception):
    """Something that the answer depends on can't be read. It is no finding, and not the absence of one."""


# ---------------------------------------------------------------------------------------------------------------
# The tree of a commit, and nothing else.

@dataclass(frozen=True)
class Tree:
    rev: str
    blobs: Mapping[str, str]                     # path → git's name for the text
    texts: Mapping[str, str]                     # of the paths that `wanted` takes


def git(repo: str, *args: str, stdin: bytes | None = None) -> bytes:
    r = subprocess.run(["git", *args], cwd=repo, input=stdin, capture_output=True, check=False)
    if r.returncode != 0:
        raise Unknown(f"git {args[0]}: {r.stderr.decode(errors='replace').strip()[:200]}")
    return r.stdout


def wanted(path: str) -> bool:
    if path.startswith("agda/"):
        return False
    return path.endswith((".lean", ".sh", ".py", ".yml", ".md", ".entry")) or path.endswith(LAKEFILE)


def read_tree(repo: str, rev: str, known: dict[str, str] | None = None) -> Tree:
    """`known`: texts by blob, filled as they are read, for a caller that reads many commits."""
    known = {} if known is None else known
    sha = git(repo, "rev-parse", "--verify", "--end-of-options", f"{rev}^{{commit}}").decode().strip()
    blobs: dict[str, str] = {}
    for l in git(repo, "ls-tree", "-r", "-z", sha).decode().split("\0"):
        if l:
            (mode, kind, blob), path = l.split("\t", 1)[0].split(), l.split("\t", 1)[1]
            if kind == "blob" and mode != "120000":
                blobs[path] = blob
    need = sorted({b for p, b in blobs.items() if wanted(p)} - known.keys())
    out, at = git(repo, "cat-file", "--batch", stdin="".join(b + "\n" for b in need).encode()), 0
    for b in need:
        end = out.index(b"\n", at)
        name, _, size = out[at:end].decode().split()
        assert name == b
        known[b] = out[end + 1:end + 1 + int(size)].decode(errors="replace")
        at = end + 2 + int(size)
    texts = {p: known[b] for p, b in blobs.items() if wanted(p)}
    return Tree(sha, blobs, texts | written_lists(texts))


def configurations(tree: Tree) -> frozenset[str]:
    """The Lean lakefiles of the packages in this repository that the project requires: Lake loads them for each build."""
    required = tomllib.loads(tree.texts[LAKEFILE]).get("require", [])
    return frozenset(folder(r["path"]) + "lakefile.lean" for r in required if "path" in r)


def written_lists(texts: Mapping[str, str]) -> dict[str, str]:
    """The three modules that the build writes and no commit holds (step I43), at the paths where it writes them, as their import
    lines. {} for a commit from before that step."""
    if "lists/lakefile.lean" not in texts:
        return {}
    inventory, entries, e5 = texts["Audit/Inventory.lean"], "Audit/examples/", "Cleap/Bridge/E5Fixtures/"
    job = {"Cleap.Bridge.AuditAllImports"}
    for name in ("auditJobs", "aboveAudit", "fixtureModules", "separateModules"):
        found = re.search(rf"^def {name} : List \w+ := \[(.*?)\]$", inventory, re.MULTILINE | re.DOTALL)
        if found is None:
            raise Unknown(f"Audit/Inventory.lean has no list {name}")
        job |= set(re.findall(r"`([\w.]+\w)", re.sub(r'"[^"\n]*"', "", found.group(1))))
    examples = {p[len(entries):-len(".entry")] for p in texts if p.startswith(entries) and p.endswith(".entry")}
    fixtures = {p[:-len(".lean")].replace("/", ".") for p in texts if p.startswith(e5) and p.endswith(".lean")}
    lists = {"Cleap/Bridge/AuditAllImports": examples - job, "Cleap/Bridge/E5Fixtures": fixtures, "Audit/InventoryExamples": {"Audit.Library"}}
    return {f".lake/build/lists/{p}.lean": "".join(f"import {m}\n" for m in sorted(ms)) for p, ms in lists.items()}


# ---------------------------------------------------------------------------------------------------------------
# Lake's targets (pure).

@dataclass(frozen=True)
class Target:
    package: str                                 # the directory of its lakefile, "" for the repository's
    name: str
    src: str                                     # the directory that module names are read from, "" or ending in "/"
    roots: tuple[str, ...]                       # what it builds, as module names or Lake's globs `M.*` and `M.+`
    default: bool

    @property
    def label(self) -> str:
        return f"{self.package}:{self.name}" if self.package else self.name


def folder(*parts: str) -> str:
    p = str(PurePosixPath(*[x for x in parts if x] or ["."]))
    return "" if p == "." else p + "/"


def targets(tree: Tree) -> tuple[Target, ...]:
    out: list[Target] = []
    for path in sorted(p for p in tree.texts if PurePosixPath(p).name == LAKEFILE):
        package = folder(str(PurePosixPath(path).parent))
        try:
            d = tomllib.loads(tree.texts[path])
        except tomllib.TOMLDecodeError as e:
            raise Unknown(f"{path}: {e}") from e
        default = set(d.get("defaultTargets", []))
        for kind in ("lean_lib", "lean_exe"):
            for t in d.get(kind, []):
                roots = [t.get("root", t["name"])] if kind == "lean_exe" else t.get("globs", t.get("roots", [t["name"]]))
                out.append(Target(package, t["name"], folder(package, d.get("srcDir", ""), t.get("srcDir", "")),
                                  tuple([roots] if isinstance(roots, str) else roots), t["name"] in default))
        if missing := default - {t.name for t in out if t.package == package}:
            raise Unknown(f"{path}: the default targets {sorted(missing)} are neither libraries nor executables, which this can't follow")
    if not any(t.package == "" for t in out):
        raise Unknown(f"no {LAKEFILE} with a target at the top of the tree")
    return tuple(out)


@lru_cache(maxsize=None)
def imports(text: str) -> tuple[str, ...] | str:
    """The modules of the header as Lean reads it, so no import in a comment; a string: why it can't be read."""
    try:
        return tuple(lean_header.parse(text).modules())
    except lean_header.HeaderError as e:
        return str(e)


@dataclass(frozen=True)
class Graph:
    """Paths, not module names: two packages may each have a module `Measure`."""
    tree: Tree
    sources: Mapping[str, tuple[str, ...]]       # package → the directories that its modules are read from
    ours: frozenset[str]                         # the first parts of the names of the repository's own modules

    @staticmethod
    def of(tree: Tree, ts: tuple[Target, ...]) -> Graph:
        src: dict[str, tuple[str, ...]] = {}
        for t in ts:
            src[t.package] = tuple(dict.fromkeys((*src.get(t.package, ()), t.src)))
        return Graph(tree, src, frozenset(r.split(".", 1)[0] for t in ts if not t.package for r in t.roots))

    def file(self, package: str, module: str) -> str | None:
        """The file of an imported module: the package's own, else the repository's; None for Lean's or another dependency's."""
        rel = module.replace(".", "/") + ".lean"
        for p in dict.fromkeys((package, "")):
            found = [s + rel for s in self.sources.get(p, ()) if s + rel in self.tree.texts]
            if len(found) > 1:
                raise Unknown(f"the module {module} may be any of {found}")
            if found:
                return found[0]
        return None

    def heads(self, t: Target) -> dict[str, str]:
        """The files that the target names: path → by which of its roots."""
        out: dict[str, str] = {}
        for r in t.roots:
            stem = r[:-2] if r.endswith((".*", ".+")) else r
            base = t.src + stem.replace(".", "/")
            if not r.endswith(".+"):
                if base + ".lean" not in self.tree.texts and not r.endswith(".*"):
                    raise Unknown(f"the target {t.label} names {stem}, which has no file")
                if base + ".lean" in self.tree.texts:
                    out[base + ".lean"] = r
            if r != stem:
                out |= {p: r for p in self.tree.texts if p.startswith(base + "/") and p.endswith(".lean")}
        return out

    def closure(self, package: str, heads: Iterable[str]) -> frozenset[str]:
        seen: set[str] = set()
        todo = list(heads)
        while todo:
            p = todo.pop()
            if p in seen:
                continue
            seen.add(p)
            found = imports(self.tree.texts[p])
            if isinstance(found, str):
                raise Unknown(f"the header of {p}: {found}")
            home = package if package and p.startswith(package) else ""
            for m in found:
                q = self.file(home, m)
                if q is not None:
                    todo.append(q)
                elif m.split(".", 1)[0] in self.ours:       # a rename that missed an importer, say: Lake stops here too
                    raise Unknown(f"{p} imports {m}, which has no file")
        return frozenset(seen)


# ---------------------------------------------------------------------------------------------------------------
# Who names a target or a file (pure). Text, so evidence and no proof: each answer carries the line's file.

@dataclass(frozen=True)
class Naming:
    where: str
    often: Often


CI: Final = (".github/workflows/ci.yml", "scripts/test-checks.sh", "scripts/checks.d/", ".github/actions/")     # test-checks.sh runs checks.d
WEEKLY: Final = ".github/workflows/audit-full.yml"


def frequencies(scripts: Mapping[str, str]) -> dict[str, Often]:
    """How often each script runs: those of CI's jobs, and what these name by path, one step on; then the weekly ones."""
    def named(texts: Iterable[str]) -> set[str]:
        found = {m for t in texts for m in re.findall(r"scripts/[\w./-]+\.(?:sh|py)", t)}
        return found & scripts.keys()
    ci = {p for p in scripts if p.startswith(CI)}
    ci |= named(scripts[p] for p in ci)
    weekly = {p for p in (WEEKLY,) if p in scripts}
    weekly |= named(scripts[p] for p in weekly)
    return {p: "each change" if p in ci else "weekly" if p in weekly else "by hand" for p in scripts}


ORDER: Final[Mapping[Often, int]] = {"each change": 0, "weekly": 1, "by hand": 2}


def code(tree: Tree) -> dict[str, str]:
    """The scripts and workflows, without the lines that are comments."""
    return {p: "\n".join(l for l in t.splitlines() if not l.lstrip().startswith("#")) for p, t in tree.texts.items()
            if p.endswith((".sh", ".py", ".yml")) and not p.startswith("scripts/i30/")}


BUILDS: Final = re.compile(r"\blake build((?: +[\w.:+-]+)+)")


def explicit_builds(scripts: Mapping[str, str], often: Mapping[str, Often]) -> dict[str, Naming]:
    """What the scripts and workflows pass to `lake build`: name → the most frequent of its uses."""
    out: dict[str, Naming] = {}
    for p in sorted(scripts):
        for m in BUILDS.finditer(scripts[p]):
            for word in m.group(1).split():
                n = Naming(p, often[p])
                if not word.startswith("-") and (word not in out or ORDER[n.often] < ORDER[out[word].often]):
                    out[word] = n
    return out


def step_of(path: str) -> str:
    """The directory under scripts/ that a file belongs to, "scripts/" for one that lies there itself."""
    parts = path.split("/")
    return "/".join(parts[:2]) + "/" if len(parts) > 2 else "scripts/"


def named_by(path: str, texts: Mapping[str, str], often: Mapping[str, Often]) -> Naming | None:
    """The first text that names a script's file: by its path, or by a directory of it below scripts/<step>/; in its own step also by its
    name, by its module's name, or by the bare stem in quotation marks. Each of these is how some file of the baseline is in fact named."""
    step, name = step_of(path), PurePosixPath(path).name
    module, stem = path[len(step):-len(".lean")].replace("/", "."), name[:-len(".lean")]
    parents = [str(d) for d in PurePosixPath(path).parents if len(d.parts) > 2]
    far = re.compile("|".join([re.escape(path), *(rf"{re.escape(d)}(?=[\s\"'`)]|$)" for d in parents)]), re.M)
    near = re.compile(rf"(?<![\w-]){re.escape(name)}(?!\w)|[\"']{re.escape(stem)}[\"']" + (rf"|(?<![\w.]){re.escape(module)}(?![\w.])" if "." in module else ""))
    hits = [p for p in sorted(texts) if p != path and (far.search(texts[p]) or (step != "scripts/" and p.startswith(step) and near.search(texts[p])))]
    return min((Naming(p, often.get(p, "by hand")) for p in hits), key=lambda n: ORDER[n.often], default=None)


# ---------------------------------------------------------------------------------------------------------------
# The census (pure).

@dataclass(frozen=True)
class Row:
    path: str
    role: Role
    build: Build
    by: tuple[str, ...]                          # the targets that reach it, or the text that names it
    direct: bool                                 # a target or an aggregate root names it itself
    often: Often | None                          # None: nothing elaborates it that this knows of
    loaded: bool                                 # by `lake test`
    in_audit: bool                               # in the scope of the audit of generated code
    checks: int
    finding: Finding | None


@dataclass(frozen=True)
class Census:
    rev: str
    rows: tuple[Row, ...]

    def findings(self) -> dict[str, Finding]:
        return {r.path: r.finding for r in self.rows if r.finding is not None}


FIXTURES: Final = re.compile(r"^def fixtureModules : List Entry := \[\n(.*?)^ *\]", re.M | re.S)


def roles(tree: Tree) -> dict[str, Role]:
    """The inventory's word for each file that it lists. A library module says so itself (`library_module c`) or is in the list."""
    out: dict[str, Role] = {}

    def put(module: str, role: Role) -> None:
        out[module.replace(".", "/") + ".lean"] = role
    for m in re.findall(r"^ *\(`([\w.]+),", tree.texts.get("Audit/Library.lean", ""), re.M):
        put(m, "library")
    for p in tree.texts:
        if p.startswith("Audit/examples/") and p.endswith(".entry"):
            put(p[len("Audit/examples/"):-len(".entry")], "example")
    for block in FIXTURES.findall(tree.texts.get("Audit/Inventory.lean", "")):
        for m in re.findall(r"^ *\(`([\w.]+),", block, re.M):
            put(m, "fixture")
    return out


def census(tree: Tree) -> Census:
    ts = targets(tree)
    graph, listed, scripts = Graph.of(tree, ts), roles(tree), code(tree)
    documents = {p: t for p, t in tree.texts.items() if p.endswith(".md")}
    heads = {t: graph.heads(t) for t in ts}
    reach = {t: graph.closure(t.package, heads[t]) for t in ts}
    often = frequencies(scripts)
    asked = explicit_builds(scripts, often)

    def how_often(t: Target) -> Naming | None:
        if t.default and not t.package:
            return Naming(LAKEFILE, "each change")
        names = [n for w, n in asked.items() if (w == t.name and (not t.package or n.where.startswith(t.package)))]
        return min(names, key=lambda n: ORDER[n.often], default=None)
    uses = {t: how_often(t) for t in ts}
    # A module, and no target, may be asked for by name.
    alone = {p: n for w, n in asked.items() if (p := graph.file("", w)) is not None and w not in {t.name for t in ts}}
    alone_reach = {p: graph.closure("", [p]) for p in alone}
    tested = [t for t in ts if t.default and not t.package and t.name in ("KicsLean", "bench", "Cleap", "CleapTests")]
    job = graph.file("", AUDIT_JOB)
    audit = graph.closure("", [job]) if job else frozenset()
    # `lake test` loads the inventory's main environment, which the audit's imports reach by H3 and I19, and its own roots.
    loaded = audit.union(*(reach[t] for t in tested)) | {p for p, r in listed.items() if r != "fixture" and p in tree.texts and not standalone(tree, p)}
    loaded = graph.closure("", loaded)
    aggregated = {q for r in TEST_ROOTS & tree.texts.keys() for m in imports(tree.texts[r]) if (q := graph.file("", m)) is not None}

    outside = {p for p in tree.texts if p.startswith(OUTSIDE)}

    def by_script(p: str, role: Role) -> Naming | None:
        """A script that names a file of the project proper mostly reads it as text (scripts/check-classical.sh names many tests), and that
        builds nothing. It counts only for a negative fixture that a self-test names: the text is then what is tested."""
        n = named_by(p, scripts, often)
        return n if n is None or p in outside or (role == "fixture" and n.where.startswith(CI)) else None

    rows = []
    for p in sorted(q for q in tree.texts if q.endswith(".lean") and q not in configurations(tree)):
        role: Role = "test root" if p in TEST_ROOTS else "generated" if p in GENERATED else listed.get(p) or ("script" if p.startswith(OUTSIDE) else "unlisted")
        mine = [t for t in ts if p in reach[t]]
        defaults = [t for t in mine if t.default and not t.package]
        others = [(t.label, u) for t in mine if t not in defaults and not t.package and (u := uses[t]) is not None]
        others += [(graph_name(q), alone[q]) for q, c in alone_reach.items() if p in c]
        packaged = [t for t in mine if t.package]
        build: Build
        by: tuple[str, ...]
        when: Often | None
        if defaults:
            build, by, when = "default", tuple(t.label for t in defaults), "each change"
        elif others:
            first = min(others, key=lambda x: ORDER[x[1].often])
            build, by, when = "explicit", tuple(f"{l} ({u.where})" for l, u in others), first[1].often
        elif packaged:
            build, by, when = "package", tuple(t.label for t in packaged), min((u for t in packaged if (u := uses[t]) is not None), key=lambda u: ORDER[u.often], default=Naming("", "by hand")).often
        elif (n := by_script(p, role)) is not None:
            build, by, when = "script", (n.where,), n.often
        elif (n := named_by(p, documents, {})) is not None or PurePosixPath(p).name in tree.texts[p]:
            build, by, when = "document", (n.where if n is not None else "its own text",), "by hand"
        else:
            build, by, when = "NONE", (), None
        proper = p not in outside
        finding: Finding | None = "OMISSION" if proper and when != "each change" else "STRAY" if build == "NONE" else None
        rows.append(Row(p, role, build, by, any(p in heads[t] for t in mine) or p in aggregated, when, p in loaded, p in audit, len(CHECK.findall(tree.texts[p])), finding))
    return Census(tree.rev, tuple(rows))


def graph_name(path: str) -> str:
    return path[:-len(".lean")].replace("/", ".")


def standalone(tree: Tree, path: str) -> bool:
    """In `separateModules`: loaded by the coverage program on their own, and not by `lake test`."""
    block = tree.texts.get("Audit/Inventory.lean", "").partition("def separateModules : List Entry := [")[2].partition("\n  ]")[0]
    return f"(`{graph_name(path)}," in block


# ---------------------------------------------------------------------------------------------------------------
# Two commits, and a build.

@dataclass(frozen=True)
class Change:
    """Sets of files, never counts: a new omission can't hide behind one that went away."""
    old: tuple[str, ...]                         # findings that the base has too
    moved: tuple[tuple[str, str], ...]           # a finding of the base under a new name
    new: tuple[str, ...]
    gone: tuple[str, ...]                        # findings of the base that are none now


def compare(base: Census, head: Census, renamed: Mapping[str, str]) -> Change:
    """`renamed`: new path → old path, as git sees it."""
    a, b = base.findings(), head.findings()
    moved = tuple(sorted((renamed[p], p) for p in b if p not in a and renamed.get(p) in a))
    new = tuple(sorted(b.keys() - a.keys() - {p for _, p in moved}))
    old = tuple(sorted(a.keys() & b.keys()))
    gone = tuple(sorted(a.keys() - b.keys() - {o for o, _ in moved}))
    assert {*old, *new, *(p for _, p in moved)} == b.keys()
    return Change(old, moved, new, gone)


def renames(repo: str, base: str, head: str) -> dict[str, str]:
    out = git(repo, "diff", "-M", "--diff-filter=R", "--name-status", "-z", base, head).decode().split("\0")
    return {out[i + 2]: out[i + 1] for i in range(0, len(out) - 2, 3)}


@dataclass(frozen=True)
class Artefacts:
    unbuilt: tuple[str, ...]                     # a default target reaches the file, and there is no compiled module
    stale: tuple[str, ...]                       # a compiled module that no default target reaches, though its file is there
    orphaned: tuple[str, ...]                    # a compiled module without a file


def compiled(built: Path) -> frozenset[str]:
    if not built.is_dir():
        raise Unknown(f"{built} is no directory: nothing was built there")
    return frozenset(str(p.relative_to(built))[:-len(".olean")] + ".lean" for p in built.rglob("*.olean"))


def against_build(c: Census, there: frozenset[str]) -> Artefacts:
    rows = {r.path: r for r in c.rows}
    want = {p for p, r in rows.items() if r.build == "default"}
    return Artefacts(tuple(sorted(want - there)), tuple(sorted(p for p in there - want if p in rows)), tuple(sorted(there - rows.keys())))


# ---------------------------------------------------------------------------------------------------------------

def line(r: Row) -> str:
    how = "named by itself" if r.direct else "through imports"
    return (f"{r.finding or '-':8} {r.path}: {r.role}; build: {r.build}" + (f", {how}, {r.often}" if r.build in ("default", "explicit", "package") else f", {r.often}" if r.often else "")
            + (f", by {', '.join(r.by)}" if r.by else "") + f"; lake test {'loads it' if r.loaded else 'does not load it'}; generated code {'audited' if r.in_audit else 'not in the audit'}; {r.checks} checks")


def main() -> int:
    a = argparse.ArgumentParser(description=(__doc__ or "").split("\n", 1)[0])
    a.add_argument("rev", nargs="?", default="HEAD")
    a.add_argument("--against")
    a.add_argument("--built", type=Path)
    a.add_argument("--json", action="store_true")
    a.add_argument("--all", action="store_true")
    a.add_argument("--repo", default=".")
    o = a.parse_args()
    try:
        known: dict[str, str] = {}
        c = census(read_tree(o.repo, o.rev, known))
        change = None
        if o.against:
            b = census(read_tree(o.repo, o.against, known))
            change = compare(b, c, renames(o.repo, b.rev, c.rev))
        built = against_build(c, compiled(o.built)) if o.built else None
    except Unknown as e:
        print(json.dumps({"unknown": str(e)}) if o.json else f"UNKNOWN: {e}")
        return 2
    if o.json:
        said: dict[str, Any] = {"census": dataclasses.asdict(c), "change": change and dataclasses.asdict(change), "built": built and dataclasses.asdict(built)}
        print(json.dumps(said, indent=1))
    else:
        rows = {r.path: r for r in c.rows}
        print(f"{len(rows)} Lean files at {c.rev[:10]}: " + ", ".join(f"{n} {k}" for k in ("default", "explicit", "package", "script", "document", "NONE") if (n := sum(r.build == k for r in c.rows))))
        for r in c.rows:
            if o.all or (r.finding and change is None):
                print(line(r))
        if change is not None:
            for title, paths in (("introduced", change.new), ("in the base already", change.old), ("in the base under another name", tuple(p for _, p in change.moved))):
                print(f"{title}: {len(paths)}", *(line(rows[p]) for p in paths), sep="\n  ")
            print(f"no finding any more: {', '.join(change.gone) or 'none'}")
        if built is not None:
            for title, paths in (("expected and not compiled", built.unbuilt), ("compiled, but no default target reaches it now", built.stale), ("compiled, and its file is gone", built.orphaned)):
                print(f"{title}: {len(paths)}", *paths, sep="\n  ")
    return int(bool(change.new if change is not None else c.findings()))


if __name__ == "__main__":
    sys.exit(main())
